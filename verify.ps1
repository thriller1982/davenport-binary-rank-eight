param([switch] $Clean)

$ErrorActionPreference = 'Stop'
$root = $PSScriptRoot
$modules = [ordered]@{
    Binary = 'Init'
    Spectrum = 'Binary'
    Extremal = 'Spectrum'
    Transfer = 'Extremal'
    Witness = 'Transfer'
    Audit = 'Witness'
}
$theorems = @(
    'Davenport.fourier_eight_lower', 'Davenport.nu_eight_lower',
    'Davenport.nu_seven_lower', 'Davenport.nu_nine_lower',
    'Davenport.base_witness', 'Davenport.davenport_exact'
)
$standardAxioms = @('propext', 'Classical.choice', 'Quot.sound')
$build = Join-Path $root '.lean-build'
$leanEntry = Join-Path (Split-Path -Parent $root) 'Enter-Lean.ps1'
$originalLeanPath = $env:LEAN_PATH
$originalPath = $env:PATH

function Wait-ForLeanSlot {
    while (Get-Process lean, lean4, lake, leanc -ErrorAction SilentlyContinue) {
        Write-Host 'Waiting for the existing Lean process to exit.'
        Start-Sleep -Seconds 3
    }
}

Push-Location -LiteralPath $root
try {
    foreach ($module in $modules.Keys) {
        $source = Get-Content -LiteralPath "$module.lean" -Raw -Encoding UTF8
        if ($source -cmatch '\b(sorry|admit|axiom|native_decide|unsafe)\b') {
            throw "Prohibited declaration or tactic in $module.lean"
        }
        $imports = [regex]::Matches($source, '(?m)^\s*import\s+([^\r\n]+)')
        if ($imports.Count -ne 1 -or $imports[0].Groups[1].Value.Trim() -cne $modules[$module]) {
            throw "Unexpected import in $module.lean"
        }
    }

    if (-not (Test-Path -LiteralPath $build)) {
        New-Item -ItemType Directory -Path $build | Out-Null
    }
    if ((Get-Item -LiteralPath $build).Attributes -band [IO.FileAttributes]::ReparsePoint) {
        throw 'The Lean output directory must be a local directory.'
    }
    if ($Clean) {
        foreach ($module in $modules.Keys) {
            foreach ($extension in @('olean', 'ilean')) {
                foreach ($parent in @($root, $build)) {
                    $object = Join-Path $parent "$module.$extension"
                    if (Test-Path -LiteralPath $object -PathType Leaf) { Remove-Item -LiteralPath $object }
                }
            }
        }
        if (Get-ChildItem -LiteralPath $build -Force) {
            throw 'Unexpected files in the clean Lean output directory.'
        }
        Write-Output 'Clean: all project module caches cleared.'
    }

    if (Test-Path -LiteralPath $leanEntry -PathType Leaf) { . $leanEntry }
    $env:LEAN_PATH = $build
    Wait-ForLeanSlot
    $version = & lean --version
    if ($LASTEXITCODE -ne 0 -or $version -notmatch '^Lean \(version 4\.14\.0,') {
        throw "Expected Lean 4.14.0, got $version"
    }
    Write-Output $version
    $timer = [Diagnostics.Stopwatch]::StartNew()
    $actualAxioms = @()
    $audited = @()
    foreach ($module in $modules.Keys) {
        Wait-ForLeanSlot
        Write-Output "lean -j1 -M1024 --trust=0 $module.lean"
        $output = & lean -j1 -M1024 --trust=0 -o (Join-Path $build "$module.olean") "$module.lean" 2>&1
        $status = $LASTEXITCODE
        foreach ($line in $output) { Write-Output $line.ToString() }
        if ($status -ne 0) { throw "Lean returned $status for $module.lean" }
        if ($module -cne 'Audit') { continue }
        foreach ($line in $output) {
            if ($line.ToString() -cmatch "^'([^']+)' depends on axioms: \[(.*)\]$") {
                $audited += $Matches[1]
                $actualAxioms += $Matches[2] -split ',\s*'
            }
        }
    }
    if (Compare-Object @($theorems | Sort-Object) @($audited | Sort-Object) -CaseSensitive) {
        throw 'Audit did not report the expected theorem inventory.'
    }
    if (Compare-Object @($standardAxioms | Sort-Object) @($actualAxioms | Sort-Object -Unique) -CaseSensitive) {
        throw 'Audit reported a different axiom set.'
    }
    $timer.Stop()
    Write-Output ('PASS: {0} modules, {1} audited theorems, standard axioms only, {2:F2} s.' -f `
        $modules.Count, $audited.Count, $timer.Elapsed.TotalSeconds)
} finally {
    $env:LEAN_PATH = $originalLeanPath
    $env:PATH = $originalPath
    Pop-Location
}
