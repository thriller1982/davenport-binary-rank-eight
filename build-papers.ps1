$ErrorActionPreference = 'Stop'
Push-Location -LiteralPath $PSScriptRoot
try {
    $build = Join-Path $PSScriptRoot '.paper-build'
    if (-not (Test-Path -LiteralPath $build)) {
        New-Item -ItemType Directory -Path $build | Out-Null
    }
    foreach ($paper in @('paper-en', 'paper-zh')) {
        for ($pass = 1; $pass -le 2; $pass++) {
            & xelatex --disable-installer -no-shell-escape -halt-on-error -interaction=nonstopmode `
                "-output-directory=$build" "$paper.tex"
            if ($LASTEXITCODE -ne 0) { throw "XeLaTeX failed for $paper.tex on pass $pass." }
        }
        Copy-Item -LiteralPath (Join-Path $build "$paper.pdf") -Destination $PSScriptRoot -Force
    }
} finally {
    Pop-Location
}
