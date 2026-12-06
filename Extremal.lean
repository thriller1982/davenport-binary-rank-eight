import Spectrum

namespace Davenport

theorem sum_nonneg {d} (f : Vec d → Int) (h : ∀ x, 0 ≤ f x) : 0 ≤ sum d f := by
  have he := sum_le d (fun _ => 0) f h
  simpa [sum_const] using he

theorem term_le_sum {d} (f : Vec d → Int) (h : ∀ x, 0 ≤ f x) (x : Vec d) : f x ≤ sum d f := by
  rw [← sum_at d x f]
  apply sum_le
  intro y
  split <;> simp_all

private theorem sign_card_nonneg {d} (a : Vec d → Int) :
    0 ≤ sum d (fun u => pos (a u)) ∧ 0 ≤ sum d (fun u => neg (a u)) := by
  constructor <;> apply sum_nonneg <;> intro u
  · unfold pos; split <;> decide
  · unfold neg; split <;> decide

private theorem square_limit {n k : Int} (hn : 0 ≤ n) (hk : n ≤ k) : n * n ≤ k * k := by
  have h₀ := Int.mul_le_mul_of_nonneg_left hk hn
  have h₁ := Int.mul_le_mul_of_nonneg_right hk (show 0 ≤ k by omega)
  exact Int.le_trans h₀ h₁

private theorem pq_square (p q : Int) : 4 * (p*q) ≤ (p+q)*(p+q) := by
  have hs : 0 ≤ (p-q)*(p-q) := by
    by_cases h : q ≤ p
    · exact Int.mul_nonneg (by omega) (by omega)
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  simp only [Int.sub_mul, Int.mul_sub] at hs
  simp only [Int.add_mul, Int.mul_add, Int.mul_comm q p]
  rw [Int.mul_comm q p] at hs
  omega

private theorem odd_bound {d : Nat} {a : Vec (d+1) → Int} (hn : normalized a)
    (hz : singleZero a) (hp : (2 : Int)^(d+1) % 3 = 2) :
    4 * ((2 : Int)^(d+1) - 1) ≤ card a * card a - card a +
      2 * (sum (d+1) (fun x => pos (a x)) * sum (d+1) (fun x => neg (a x))) := by
  have h (x : Vec (d+1)) : (if x = zero (d+1) then 0 else (4 : Int)) ≤
      (if x = zero (d+1) then 0 else pairs a x + opposite a x) := by
    by_cases hx : x = zero (d+1)
    · simp [hx]
    · have hres := conv_residue hz 2 (Or.inr rfl) hp x
      rw [if_neg hx, pairs_opposite hn] at hres
      have he := even_pairs a x hx
      have hb := opposite_bounds hn x
      simp only [if_neg hx]
      omega
  have ht := sum_le (d+1) _ _ h
  rw [sum_ne, sum_const, sum_ne, sum_add, sum_pairs, sum_opposite, pairs_zero, opposite_zero] at ht
  omega

theorem nu_seven_lower (a : Vec 7 → Int) (hn : normalized a) (hz : singleZero a) : 20 ≤ card a := by
  have hm := conv_residue hz 2 (Or.inr rfl) (by decide : (2 : Int)^7 % 3 = 2) (zero 7)
  rw [if_pos rfl, normalized_square hn] at hm
  have ht := odd_bound hn hz (by decide : (2 : Int)^7 % 3 = 2)
  have hq := pq_square (sum 7 (fun x => pos (a x))) (sum 7 (fun x => neg (a x)))
  rw [← support_signs hn] at hq
  have hp := (card_bounds a).1
  by_cases hl : 20 ≤ card a
  · exact hl
  · have hs := square_limit hp (show card a ≤ 17 by omega)
    change 508 ≤ card a * card a - card a +
      2 * (sum 7 (fun x => pos (a x)) * sum 7 (fun x => neg (a x))) at ht
    omega

theorem nu_nine_lower (a : Vec 9 → Int) (hn : normalized a) (hz : singleZero a) : 38 ≤ card a := by
  have hm := conv_residue hz 2 (Or.inr rfl) (by decide : (2 : Int)^9 % 3 = 2) (zero 9)
  rw [if_pos rfl, normalized_square hn] at hm
  have ht := odd_bound hn hz (by decide : (2 : Int)^9 % 3 = 2)
  have hq := pq_square (sum 9 (fun x => pos (a x))) (sum 9 (fun x => neg (a x)))
  rw [← support_signs hn] at hq
  have hp := (card_bounds a).1
  by_cases hl : 38 ≤ card a
  · exact hl
  · have hs := square_limit hp (show card a ≤ 35 by omega)
    change 2044 ≤ card a * card a - card a +
      2 * (sum 9 (fun x => pos (a x)) * sum 9 (fun x => neg (a x))) at ht
    omega

private theorem card_of_small (a : Vec 8 → Int) (hn : normalized a) (hz : singleZero a)
    (hs : card a < 27) : card a = 24 := by
  have hm := conv_residue hz 1 (Or.inl rfl) (by decide : (2 : Int)^8 % 3 = 1) (zero 8)
  rw [if_pos rfl, normalized_square hn] at hm
  have h (x : Vec 8) : (if x = zero 8 then 0 else (2 : Int)) ≤
      (if x = zero 8 then 0 else pairs a x) := by
    by_cases hx : x = zero 8
    · simp [hx]
    · have hr := conv_residue hz 1 (Or.inl rfl) (by decide : (2 : Int)^8 % 3 = 1) x
      rw [if_neg hx, pairs_opposite hn] at hr
      have he := even_pairs a x hx
      have ho := opposite_bounds hn x
      simp only [if_neg hx]
      omega
  have ht := sum_le 8 _ _ h
  rw [sum_ne, sum_const, sum_ne, sum_pairs, pairs_zero] at ht
  change 512 - 2 ≤ _ at ht
  by_cases he : card a = 24
  · exact he
  · have hpos := (card_bounds a).1
    have hl := square_limit hpos (show card a ≤ 21 by omega)
    omega

private theorem sign_single (a : Vec 8 → Int) (hn : normalized a) (hz : singleZero a)
    (hc : card a = 24) : (∀ u, a u ≠ -1) ∨ ∀ u, a u ≠ 1 := by
  have hp (x : Vec 8) : (if x = zero 8 then 0 else opposite a x) ≤
      (if x = zero 8 then 0 else 2 * (pairs a x - 2)) := by
    by_cases hx : x = zero 8
    · simp [hx]
    · have hr := conv_residue hz 1 (Or.inl rfl) (by decide : (2 : Int)^8 % 3 = 1) x
      rw [if_neg hx, pairs_opposite hn] at hr
      have he := even_pairs a x hx
      have ho := opposite_bounds hn x
      simp only [if_neg hx]
      omega
  have ht := sum_le 8 _ _ hp
  rw [sum_ne, sum_opposite, opposite_zero, sum_ne, mul_sum, sum_sub, sum_pairs, sum_const, pairs_zero, hc] at ht
  let p := sum 8 (fun x => pos (a x))
  let q := sum 8 (fun x => neg (a x))
  change 2 * (p*q) - 0 ≤ 84 at ht
  have he : p+q=24 := (support_signs hn).symm.trans hc
  have hmod := (hz (zero 8)).mpr rfl
  rw [transform_zero, sum_signs hn] at hmod
  change (p-q) % 3 = 0 at hmod
  have hnon := sign_card_nonneg a
  have hzero : p=0 ∨ q=0 := by
    change 0 ≤ p ∧ 0 ≤ q at hnon
    by_cases h : p = 0
    · exact Or.inl h
    · apply Or.inr
      by_cases h' : q = 0
      · exact h'
      · have hpz : p ≥ 3 := by omega
        have hqz : q ≥ 3 := by omega
        have hm := Int.mul_nonneg (show 0 ≤ p-3 by omega) (show 0 ≤ q-3 by omega)
        simp only [Int.sub_mul, Int.mul_sub] at hm
        omega
  rcases hzero with hp0 | hq0
  · right
    intro x hx
    have h := term_le_sum (fun x => pos (a x)) (by intro y; change 0 ≤ pos (a y); unfold pos; split <;> decide) x
    change pos (a x) ≤ p at h
    rw [hp0, hx] at h
    change (1 : Int) ≤ 0 at h
    omega
  · left
    intro x hx
    have h := term_le_sum (fun x => neg (a x)) (by intro y; change 0 ≤ neg (a y); unfold neg; split <;> decide) x
    change neg (a x) ≤ q at h
    rw [hq0, hx] at h
    change (1 : Int) ≤ 0 at h
    omega

private theorem sum_transform {d} (a : Vec d → Int) : sum d (transform a) = (2 : Int)^d * a (zero d) := by
  rw [← transform_zero, transform_twice]

private theorem sum_square_transform {d} (a : Vec d → Int) :
    sum d (fun x => transform a x * transform a x) = (2 : Int)^d * sum d (fun u => a u * a u) := by
  simp only [← transform_convolution, sum_transform, convolution, add_zero]

private theorem flag (a : Vec 8 → Int) (ha : ∀ x, a x = 0 ∨ a x = 1)
    (hn : normalized a) (hz : singleZero a) (hc : card a = 24) :
    ∃ b : Vec 8 → Int, b (zero 8) = 0 ∧ (∀ x, b x = 0 ∨ b x = 1) ∧ sum 8 b = 7 ∧
      (∀ u, convolution a a u = 2 + 6 * b u + (if u = zero 8 then 22 else 0)) := by
  have hi : (fun x => indicator (a x)) = a := by
    funext x
    rcases ha x with h | h <;> rw [h] <;> decide
  have hh (u : Vec 8) : opposite a u = 0 := by
    unfold opposite
    have h (x : Vec 8) : neg (a x) = 0 := by
      rcases ha x with he | he <;> rw [he] <;> decide
    simp [h, sum_const]
  have he (u : Vec 8) (hu : u ≠ zero 8) : pairs a u = 2 ∨ pairs a u = 8 := by
    have hm := conv_residue hz 1 (Or.inl rfl) (by decide : (2 : Int)^8 % 3 = 1) u
    rw [if_neg hu, pairs_opposite hn, hh u] at hm
    have hp := (even_pairs a u hu).1
    obtain ⟨f, hfn, hfz, hfc⟩ := fold hn hz u hu
    have hl := nu_seven_lower f hfn hfz
    have hnon := (opposite_bounds hn u).2
    rw [hc, hh u] at hfc
    rw [hh u] at hnon
    omega
  let b := fun u => if pairs a u = 8 then (1 : Int) else 0
  have hb (u : Vec 8) : convolution a a u = 2 + 6 * b u + (if u = zero 8 then 22 else 0) := by
    rw [pairs_opposite hn, hh u]
    by_cases hu : u = zero 8
    · subst u
      simp [b, pairs_zero, hc]
    · rcases he u hu with e | e <;> simp [b, e, hu]
  have h0 : b (zero 8) = 0 := by simp [b, pairs_zero, hc]
  have h01 (x : Vec 8) : b x = 0 ∨ b x = 1 := by
    unfold b
    split <;> simp
  have ht := sum_convolution a a
  have heq : sum 8 a = 24 := by
    change sum 8 (fun x => indicator (a x)) = 24 at hc
    rwa [hi] at hc
  rw [show convolution a a = _ from funext hb] at ht
  simp only [heq, sum_add, mul_sum, sum_const] at ht
  rw [sum_at 8 (zero 8) (fun _ => 22)] at ht
  change 512 + 6 * sum 8 b + 22 = 576 at ht
  exact ⟨b, h0, h01, by omega, hb⟩

private theorem walsh_int_cases (w l : Int) (lo : -7 ≤ l) (hi : l ≤ 7) (hm : l % 2 = 1)
    (he : w*w = 22+6*l) : l = 7 ∨ l = -1 ∨ l = -3 := by
  have hwb : -8 ≤ w ∧ w ≤ 8 := by
    constructor
    · by_cases hf : -8 ≤ w
      · exact hf
      · have hb := square_limit (by decide : (0 : Int) ≤ 9) (show 9 ≤ -w by omega)
        rw [Int.neg_mul_neg] at hb
        omega
    · by_cases hf : w ≤ 8
      · exact hf
      · have hb := square_limit (by decide : (0 : Int) ≤ 9) (show 9 ≤ w by omega)
        omega
  have hwl : w = -8 ∨ w = -7 ∨ w = -6 ∨ w = -5 ∨ w = -4 ∨ w = -3 ∨ w = -2 ∨ w = -1 ∨ w = 0 ∨
      w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 ∨ w = 8 := by omega
  rcases hwl with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> rw [h] at he <;> omega

private theorem avoid_four (k : Vec 8 → Int) (hs : sum 8 k = 32)
    (hb : ∀ u, k u = 0 ∨ k u = 1) (a b c d : Vec 8) :
    ∃ x, k (add a x) = 0 ∧ k (add b x) = 0 ∧ k (add c x) = 0 ∧ k (add d x) = 0 := by
  apply Classical.byContradiction
  intro hn
  have hi (x : Vec 8) : 1 ≤ k (add a x) + k (add b x) + k (add c x) + k (add d x) := by
    have he : ¬ (k (add a x) = 0 ∧ k (add b x) = 0 ∧ k (add c x) = 0 ∧ k (add d x) = 0) :=
      fun h => hn ⟨x,h⟩
    have ha := hb (add a x)
    have hb' := hb (add b x)
    have hc := hb (add c x)
    have hd := hb (add d x)
    omega
  have ht := sum_le 8 _ _ hi
  simp only [sum_const, sum_add, sum_shift, hs] at ht
  change 256 * 1 ≤ 32 + 32 + 32 + 32 at ht
  omega

private theorem cube_mod (a : Vec 8 → Int) (x y z : Vec 8) :
    (transform a (zero 8) + transform a x + (transform a y + transform a (add x y)) +
      (transform a z + transform a (add x z) + (transform a (add y z) + transform a (add (add x y) z)))) % 8 = 0 := by
  unfold transform
  simp only [← sum_add]
  rw [← show sum 8 (fun _ => 0) % 8 = 0 by simp [sum_const]]
  apply sum_mod_congr
  intro u
  simp only [χ_zero, χ_add]
  change (_ * 1 + _ * sign (dot u x) + (_ * sign (dot u y) + _ * (sign (dot u x) * sign (dot u y))) +
    (_ * sign (dot u z) + _ * (sign (dot u x) * sign (dot u z)) +
      (_ * (sign (dot u y) * sign (dot u z)) + _ * ((sign (dot u x) * sign (dot u y)) * sign (dot u z))))) % 8 = _
  cases dot u x <;> cases dot u y <;> cases dot u z <;>
    simp only [sign, Int.mul_one, Int.mul_neg, Int.neg_neg] <;> omega

private theorem uniform_impossible (a : Vec 8 → Int) (ha : ∀ x, a x = 0 ∨ a x = 1)
    (hn : normalized a) (hz : singleZero a) (hc : card a = 24) : False := by
  obtain ⟨b, hb0, hb, hbc, hconv⟩ := flag a ha hn hz hc
  let w := transform a
  let l := transform b
  have hw (x : Vec 8) : w x * w x = (if x = zero 8 then 512 else 0) + 6 * l x + 22 := by
    rw [← transform_convolution]
    simp only [transform, hconv, Int.add_mul, Int.mul_assoc, sum_add, mul_sum, sum_character']
    have he (u : Vec 8) : (if u = zero 8 then (22 : Int) else 0) * χ u x =
        if u = zero 8 then 22 else 0 := by split <;> simp_all
    simp only [he, sum_at 8 (zero 8) (fun _ => 22)]
    change 2 * (if x = zero 8 then 256 else 0) + 6 * l x + 22 = _
    split <;> simp_all
  have hl (x : Vec 8) : l x = 7 ∨ l x = -1 ∨ l x = -3 := by
    by_cases h : x = zero 8
    · subst x
      left; exact (transform_zero b).trans hbc
    · have h₀ (u : Vec 8) : -b u ≤ b u * χ u x := by
        rcases hb u with e|e <;> rw [e] <;> unfold χ <;> cases dot u x <;> decide
      have h₁ (u : Vec 8) : b u * χ u x ≤ b u := by
        rcases hb u with e|e <;> rw [e] <;> unfold χ <;> cases dot u x <;> decide
      have hl₀ := sum_le 8 _ _ h₀
      have hl₁ := sum_le 8 _ _ h₁
      rw [sum_neg, hbc] at hl₀
      rw [hbc] at hl₁
      have hp : l x % 2 = 1 := by
        have he (u : Vec 8) : (b u * χ u x) % 2 = b u % 2 := by
          unfold χ
          cases dot u x <;> simp [sign] <;> omega
        exact (sum_mod_congr 8 _ _ 2 he).trans (by rw [hbc]; decide)
      exact walsh_int_cases (w x) (l x) hl₀ hl₁ hp (by simpa only [if_neg h, Int.zero_add, Int.add_comm] using hw x)
  have hs₁ : sum 8 l = 0 := by rw [sum_transform, hb0, Int.mul_zero]
  have hs₂ : sum 8 (fun x => l x * l x) = 1792 := by
    rw [sum_square_transform]
    have he (x : Vec 8) : b x * b x = b x := by rcases hb x with e|e <;> rw [e] <;> decide
    rw [show (fun x => b x * b x) = b from funext he, hbc]
    decide
  let t (x : Vec 8) : Int := l x*l x - 6*l x - 7
  have ht (x : Vec 8) : 0 ≤ t x := by
    unfold t
    rcases hl x with e|e|e <;> rw [e] <;> decide
  have hts : sum 8 t = 0 := by
    unfold t
    rw [sum_sub, sum_sub, mul_sum, hs₂, hs₁, sum_const]
    decide
  have hl' (x : Vec 8) : l x = 7 ∨ l x = -1 := by
    rcases hl x with e|e|e
    · exact Or.inl e
    · exact Or.inr e
    · have he := term_le_sum t ht x
      rw [hts] at he
      unfold t at he
      rw [e] at he
      omega
  let k := fun x => if l x = 7 then (1 : Int) else 0
  have hk (x : Vec 8) : k x = 0 ∨ k x = 1 := by unfold k; split <;> simp
  have hks : sum 8 k = 32 := by
    have he (x : Vec 8) : l x = 8 * k x - 1 := by
      rcases hl' x with e|e <;> simp [k, e]
    rw [show l = (fun x => 8 * k x - 1) from funext he, sum_sub, mul_sum, sum_const] at hs₁
    change 8 * sum 8 k - 256 * 1 = 0 at hs₁
    omega
  have hw0 : w (zero 8) = 24 := by
    rw [show w (zero 8) = sum 8 a from transform_zero _]
    have h (x : Vec 8) : indicator (a x) = a x := by rcases ha x with e|e <;> rw [e] <;> decide
    simpa [card, h] using hc
  have hk0 : k (zero 8) = 1 := by simp [k, l, transform_zero, hbc]
  have hm (x : Vec 8) (h : k x = 0) : w x % 8 = 4 := by
    have hg : x ≠ zero 8 := by intro e; rw [e,hk0] at h; omega
    have he : l x = -1 := by
      rcases hl' x with e|e
      · simp [k,e] at h
      · exact e
    have hsq := hw x
    rw [if_neg hg, he] at hsq
    have h₀ : -4 ≤ w x := by
      by_cases h₀ : -4 ≤ w x
      · exact h₀
      · have hb := square_limit (by decide : (0 : Int) ≤ 5) (show 5 ≤ -w x by omega)
        rw [Int.neg_mul_neg] at hb
        omega
    have h₁ : w x ≤ 4 := by
      by_cases h₁ : w x ≤ 4
      · exact h₁
      · have hb := square_limit (by decide : (0 : Int) ≤ 5) (show 5 ≤ w x by omega)
        omega
    have hcases : w x = -4 ∨ w x = -3 ∨ w x = -2 ∨ w x = -1 ∨ w x = 0 ∨ w x = 1 ∨ w x = 2 ∨ w x = 3 ∨ w x = 4 := by omega
    rcases hcases with e|e|e|e|e|e|e|e|e <;> rw [e] at hsq ⊢ <;> omega
  obtain ⟨x, hx, _⟩ := avoid_four k hks hk (zero 8) (zero 8) (zero 8) (zero 8)
  obtain ⟨y, hy, hxy, _⟩ := avoid_four k hks hk (zero 8) x (zero 8) x
  obtain ⟨z, hz', hxz, hyz, hxyz⟩ := avoid_four k hks hk (zero 8) x y (add x y)
  rw [zero_add] at hx hy hz'
  have hcube := cube_mod a x y z
  change (w (zero 8) + w x + (w y + w (add x y)) +
    (w z + w (add x z) + (w (add y z) + w (add (add x y) z)))) % 8 = 0 at hcube
  rw [hw0] at hcube
  have hm₁ := hm x hx
  have hm₂ := hm y hy
  have hm₃ := hm _ hxy
  have hm₄ := hm z hz'
  have hm₅ := hm _ hxz
  have hm₆ := hm _ hyz
  have hm₇ := hm _ hxyz
  omega

theorem nu_eight_lower (a : Vec 8 → Int) (hn : normalized a) (hz : singleZero a) : 27 ≤ card a := by
  by_cases h : 27 ≤ card a
  · exact h
  · have hc := card_of_small a hn hz (by omega)
    apply False.elim
    rcases sign_single a hn hz hc with h₀|h₁
    · exact uniform_impossible a (fun x => by have h := h₀ x; have := hn x; omega) hn hz hc
    · have eq (x : Vec 8) : indicator (-a x) = indicator (a x) := by
        by_cases e : a x = 0 <;> simp [indicator, e]
      apply uniform_impossible (fun x => -a x)
      · intro x; have h := h₁ x; have := hn x; omega
      · intro x; have := hn x; change -1 ≤ -a x ∧ -a x ≤ 1; omega
      · intro x
        rw [transform_neg, ← hz x]
        omega
      · simpa only [card, eq] using hc

theorem fourier_eight_lower (f : Vec 8 → Int) (h : ∀ x, f x % 3 = 0 ↔ x = zero 8) :
    27 ≤ card (fun u => reduce3 (transform f u)) := by
  apply nu_eight_lower
  · intro x; exact reduce3_bounds _
  · intro x
    rw [transform_mod_congr _ _ _ (fun u => reduce3_mod _), transform_twice]
    change (256 * f x) % 3 = 0 ↔ x = zero 8
    rw [← h x]
    omega

end Davenport
