import Binary

namespace Davenport

def transform {d} (a : Vec d → Int) (x : Vec d) : Int :=
  sum d (fun u => a u * χ u x)

def singleZero {d} (a : Vec d → Int) : Prop :=
  ∀ x, transform a x % 3 = 0 ↔ x = zero d

def normalized {d} (a : Vec d → Int) : Prop := ∀ x, -1 ≤ a x ∧ a x ≤ 1

def indicator (x : Int) : Int := if x = 0 then 0 else 1
def pos (x : Int) : Int := if x = 1 then 1 else 0
def neg (x : Int) : Int := if x = -1 then 1 else 0
def card {d} (a : Vec d → Int) : Int := sum d (fun x => indicator (a x))

def convolution {d} (a b : Vec d → Int) (h : Vec d) : Int :=
  sum d (fun u => a u * b (add u h))

def pairs {d} (a : Vec d → Int) := convolution (fun x => indicator (a x)) (fun x => indicator (a x))

def opposite {d} (a : Vec d → Int) (h : Vec d) : Int :=
  sum d (fun u => pos (a u) * neg (a (add u h)) + neg (a u) * pos (a (add u h)))

private theorem cases_sign (x : Int) (lo : -1 ≤ x) (hi : x ≤ 1) :
    x = -1 ∨ x = 0 ∨ x = 1 := by omega

theorem transform_zero {d} (a : Vec d → Int) : transform a (zero d) = sum d a := by
  simp [transform]

theorem transform_neg {d} (a : Vec d → Int) (x : Vec d) :
    transform (fun u => -a u) x = -transform a x := by
  simp only [transform, Int.neg_mul, sum_neg]

theorem transform_convolution {d} (a b : Vec d → Int) (x : Vec d) :
    transform (convolution a b) x = transform a x * transform b x := by
  unfold transform convolution
  simp only [← sum_mul, sum_swap d d (fun h u => a u * b (add u h) * χ h x)]
  have h (u : Vec d) :
      sum d (fun h => a u * b (add u h) * χ h x) =
        (a u * χ u x) * sum d (fun v => b v * χ v x) := by
    rw [← sum_shift d u (fun h => a u * b (add u h) * χ h x)]
    have hh (v : Vec d) : add u (add u v) = v := by rw [← add_assoc, add_self, zero_add]
    simp only [hh, χ_mul, ← mul_sum]
    congr 1
    funext v
    ac_rfl
  simp only [h, sum_mul]

theorem transform_twice {d} (a : Vec d → Int) (v : Vec d) :
    transform (transform a) v = (2 : Int)^d * a v := by
  unfold transform
  simp only [← sum_mul, sum_swap d d (fun x u => a u * χ u x * χ x v)]
  have h (u : Vec d) : sum d (fun x => a u * χ u x * χ x v) =
      a u * (if u = v then (2 : Int)^d else 0) := by
    have eq (x : Vec d) : a u * χ u x * χ x v = a u * χ (add u v) x := by
      rw [χ_mul, Int.mul_assoc]
      congr 2
      simp [χ, dot_comm x v]
    simp only [eq, mul_sum, sum_character, add_eq_zero]
  simp only [h]
  have hh (u : Vec d) : a u * (if u = v then (2 : Int)^d else 0) =
      if u = v then a u * (2 : Int)^d else 0 := by split <;> simp_all
  rw [show (fun u => a u * (if u = v then (2 : Int)^d else 0)) = _ from funext hh, sum_at,
    Int.mul_comm]

theorem transform_mod_congr {d} (a b : Vec d → Int) (x : Vec d)
    (h : ∀ u, a u % 3 = b u % 3) : transform a x % 3 = transform b x % 3 := by
  apply sum_mod_congr
  intro u
  rw [Int.mul_emod, Int.mul_emod (b u), h]

theorem convolution_mod {d} {a : Vec d → Int} (h : singleZero a) (v : Vec d) :
    ((2 : Int)^d * convolution a a v) % 3 =
      ((if v = zero d then (2 : Int)^d else 0) - 1) % 3 := by
  rw [← transform_twice]
  have hs (x : Vec d) : transform (convolution a a) x % 3 =
      (if x = zero d then 0 else 1) % 3 := by
    rw [transform_convolution, Int.mul_emod]
    by_cases hz : x = zero d
    · rw [(h x).mpr hz, if_pos hz]; decide
    · have hne : transform a x % 3 ≠ 0 := fun e => hz ((h x).mp e)
      have he : transform a x % 3 = 1 ∨ transform a x % 3 = 2 := by omega
      rw [if_neg hz]
      rcases he with e | e <;> rw [e] <;> decide
  rw [transform_mod_congr _ _ _ hs]
  have hf (x : Vec d) : (if x = zero d then 0 else (1 : Int)) * χ x v =
      if x = zero d then 0 else χ v x := by
    split <;> simp_all [χ, dot_comm x v]
  simp only [transform, hf, sum_ne, sum_character, χ_zero]

theorem sum_convolution {d} (a b : Vec d → Int) :
    sum d (convolution a b) = sum d a * sum d b := by
  unfold convolution
  rw [sum_swap]
  have hh (u : Vec d) : sum d (fun h => a u * b (add u h)) = a u * sum d b := by
    rw [mul_sum, sum_shift]
  simp only [hh, sum_mul]

theorem pairs_zero {d} (a : Vec d → Int) : pairs a (zero d) = card a := by
  unfold pairs convolution card
  congr 1
  funext u
  by_cases h : a u = 0 <;> simp [indicator, h]

theorem opposite_zero {d} (a : Vec d → Int) : opposite a (zero d) = 0 := by
  unfold opposite
  simp only [add_zero]
  have hh (u : Vec d) : pos (a u) * neg (a u) + neg (a u) * pos (a u) = 0 := by
    unfold pos neg
    split <;> split <;> simp_all <;> omega
  simp [hh, sum_const]

theorem sum_opposite {d} (a : Vec d → Int) :
    sum d (opposite a) = 2 * (sum d (fun u => pos (a u)) * sum d (fun u => neg (a u))) := by
  unfold opposite
  simp only [sum_add]
  change sum d (convolution (fun u => pos (a u)) (fun u => neg (a u))) +
    sum d (convolution (fun u => neg (a u)) (fun u => pos (a u))) = _
  rw [sum_convolution, sum_convolution]
  rw [Int.mul_comm (sum d (fun u => neg (a u)))]
  omega

theorem support_signs {d} {a : Vec d → Int} (ha : normalized a) :
    card a = sum d (fun u => pos (a u)) + sum d (fun u => neg (a u)) := by
  unfold card
  rw [← sum_add]
  congr 1
  funext u
  rcases cases_sign (a u) (ha u).1 (ha u).2 with h | h | h <;> rw [h] <;> decide

theorem sum_signs {d} {a : Vec d → Int} (ha : normalized a) :
    sum d a = sum d (fun u => pos (a u)) - sum d (fun u => neg (a u)) := by
  rw [← sum_sub]
  congr 1
  funext u
  rcases cases_sign (a u) (ha u).1 (ha u).2 with h | h | h
  all_goals exact h.trans (by rw [h]; decide)

theorem pairs_opposite {d} {a : Vec d → Int} (ha : normalized a) (h : Vec d) :
    convolution a a h = pairs a h - 2 * opposite a h := by
  unfold pairs opposite convolution
  rw [← mul_sum, ← sum_sub]
  congr 1
  funext u
  change a u * a (add u h) = indicator (a u) * indicator (a (add u h)) -
    2 * (pos (a u) * neg (a (add u h)) + neg (a u) * pos (a (add u h)))
  rcases cases_sign (a u) (ha u).1 (ha u).2 with e | e | e <;>
    rcases cases_sign (a (add u h)) (ha _).1 (ha _).2 with f | f | f <;>
    rw [e,f] <;> decide

theorem opposite_bounds {d} {a : Vec d → Int} (ha : normalized a) (h : Vec d) :
    0 ≤ opposite a h ∧ opposite a h ≤ pairs a h := by
  constructor
  · rw [← show sum d (fun _ => 0) = 0 by simp [sum_const]]
    apply sum_le
    intro u
    unfold pos neg
    split <;> split <;> split <;> split <;> decide
  · apply sum_le
    intro u
    change pos (a u) * neg (a (add u h)) + neg (a u) * pos (a (add u h)) ≤
      indicator (a u) * indicator (a (add u h))
    rcases cases_sign (a u) (ha u).1 (ha u).2 with e | e | e <;>
      rcases cases_sign (a (add u h)) (ha _).1 (ha _).2 with f | f | f <;>
      rw [e,f] <;> decide

theorem even_shift {d} (h : Vec (d+1)) (hne : h ≠ zero (d+1)) (f : Vec (d+1) → Int)
    (hf : ∀ u, f (add h u) = f u) : sum (d+1) f % 2 = 0 := by
  let s := split h hne
  rw [s.sum_insert f]
  have eq (x : Vec d) : f (s.insert true x) = f (s.insert false x) := by
    simpa [s.shift_insert] using hf (s.insert false x)
  simp only [eq]
  omega

theorem even_pairs {d} (a : Vec (d+1) → Int) (h : Vec (d+1)) (hne : h ≠ zero (d+1)) :
    pairs a h % 2 = 0 ∧ opposite a h % 2 = 0 := by
  have hh (u : Vec (d+1)) : add (add h u) h = u := by
    rw [add_comm h u, add_assoc, add_self, add_zero]
  constructor
  · unfold pairs convolution
    apply even_shift h hne
    intro u
    rw [hh, add_comm h u, Int.mul_comm]
  · unfold opposite
    apply even_shift h hne
    intro u
    rw [hh, add_comm h u, Int.add_comm, Int.mul_comm (pos (a (add u h))),
      Int.mul_comm (neg (a (add u h)))]

def reduce3 (k : Int) : Int := if k % 3 = 2 then -1 else k % 3

theorem reduce3_bounds (k : Int) : -1 ≤ reduce3 k ∧ reduce3 k ≤ 1 := by
  unfold reduce3
  split <;> omega

theorem reduce3_mod (k : Int) : reduce3 k % 3 = k % 3 := by
  unfold reduce3
  split <;> omega

theorem fold {d} {a : Vec (d+1) → Int} (hn : normalized a) (hz : singleZero a)
    (h : Vec (d+1)) (hne : h ≠ zero (d+1)) :
    ∃ b : Vec d → Int, normalized b ∧ singleZero b ∧
      2 * card b = 2 * card a - pairs a h - opposite a h := by
  let s := split h hne
  let l (x : Vec d) := a (s.insert false x)
  let r (x : Vec d) := a (s.insert true x)
  let b := fun x => reduce3 (l x + r x)
  refine ⟨b, fun u => reduce3_bounds _, ?_, ?_⟩
  · intro x
    have ht : transform a (s.annihilate x) = transform (fun u => l u + r u) x := by
      unfold transform
      rw [s.sum_insert (fun u => a u * χ u (s.annihilate x))]
      simp only [χ, s.dual_insert, Int.add_mul, sum_add]
    have hh := transform_mod_congr b (fun u => l u + r u) x (fun u => reduce3_mod _)
    rw [hh, ← ht, hz, ← s.ann_zero]
    exact ⟨s.ann_inj, congrArg s.annihilate⟩
  · have hh (u : Vec (d+1)) : add u h = add h u := add_comm _ _
    have eq₀ (x : Vec d) : add (s.insert false x) h = s.insert true x := by
      rw [hh, s.shift_insert]; rfl
    have eq₁ (x : Vec d) : add (s.insert true x) h = s.insert false x := by
      rw [hh, s.shift_insert]; rfl
    have hp : pairs a h = 2 * sum d (fun x => indicator (l x) * indicator (r x)) := by
      unfold pairs convolution
      rw [s.sum_insert]
      simp only [eq₀, eq₁]
      have eq (x : Vec d) : indicator (a (s.insert true x)) * indicator (a (s.insert false x)) =
          indicator (l x) * indicator (r x) := Int.mul_comm _ _
      simp only [eq]
      change sum d (fun x => indicator (l x) * indicator (r x)) + _ = _
      omega
    have ho : opposite a h = 2 * sum d (fun x => pos (l x) * neg (r x) + neg (l x) * pos (r x)) := by
      unfold opposite
      rw [s.sum_insert]
      simp only [eq₀, eq₁]
      have eq (x : Vec d) : pos (a (s.insert true x)) * neg (a (s.insert false x)) +
          neg (a (s.insert true x)) * pos (a (s.insert false x)) =
            pos (l x) * neg (r x) + neg (l x) * pos (r x) := by
        change pos (r x) * neg (l x) + neg (r x) * pos (l x) = _
        ac_rfl
      simp only [eq]
      change sum d (fun x => pos (l x) * neg (r x) + neg (l x) * pos (r x)) + _ = _
      omega
    have hf (x : Vec d) : indicator (b x) = indicator (l x) + indicator (r x) -
        indicator (l x) * indicator (r x) - (pos (l x) * neg (r x) + neg (l x) * pos (r x)) := by
      change indicator (reduce3 (l x + r x)) = _
      rcases cases_sign (l x) (hn _).1 (hn _).2 with e | e | e <;>
        rcases cases_sign (r x) (hn _).1 (hn _).2 with f | f | f <;>
        rw [e,f] <;> decide
    unfold card
    rw [s.sum_insert (fun x => indicator (a x)), hp, ho]
    simp only [hf, sum_add, sum_sub]
    change 2 * (sum d (fun x => indicator (l x)) + sum d (fun x => indicator (r x)) - _ - _) =
      2 * (sum d (fun x => indicator (l x)) + sum d (fun x => indicator (r x))) - _ - _
    omega

theorem normalized_square {d} {a : Vec d → Int} (hn : normalized a) :
    convolution a a (zero d) = card a := by
  unfold convolution card
  congr 1
  funext u
  rw [add_zero]
  rcases cases_sign (a u) (hn _).1 (hn _).2 with e | e | e <;> rw [e] <;> decide

theorem card_bounds {d} (a : Vec d → Int) : 0 ≤ card a ∧ card a ≤ (2 : Int)^d := by
  have hl := sum_le d (fun _ => 0) (fun u => indicator (a u)) (by
    intro u; change 0 ≤ indicator (a u); unfold indicator; split <;> decide)
  have hr := sum_le d (fun u => indicator (a u)) (fun _ => 1) (by
    intro u; change indicator (a u) ≤ 1; unfold indicator; split <;> decide)
  simp [sum_const] at hl hr
  exact ⟨hl, hr⟩

theorem sum_pairs {d} (a : Vec d → Int) : sum d (pairs a) = card a * card a :=
  sum_convolution _ _

theorem conv_residue {d} {a : Vec d → Int} (hz : singleZero a) (e : Int)
    (he : e = 1 ∨ e = 2) (hp : (2 : Int)^d % 3 = e) (h : Vec d) :
    convolution a a h % 3 = (if h = zero d then 1 - e else -e) % 3 := by
  have hc := convolution_mod hz h
  rw [Int.mul_emod, hp] at hc
  by_cases hh : h = zero d
  · simp only [if_pos hh] at hc ⊢
    rcases he with rfl | rfl <;> omega
  · simp only [if_neg hh] at hc ⊢
    rcases he with rfl | rfl <;> omega

end Davenport
