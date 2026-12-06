import Extremal

namespace Davenport

def Tuple (α : Type) : Nat → Type
  | 0 => Unit
  | n+1 => α × Tuple α n

def dotRows {d : Nat} : {n : Nat} → Tuple (Vec d) n → Vec d → Vec n
  | 0, _, _ => ()
  | n+1, (u,us), x => (dot u x, @dotRows d n us x)

def select : {n : Nat} → Tuple Int n → Vec n → Int
  | 0, _, _ => 0
  | n+1, (w,ws), (b,bs) => (if b then w else 0) + @select n ws bs

def total : {n : Nat} → Tuple Int n → Int
  | 0, _ => 0
  | n+1, (w,ws) => w + @total n ws

def Additive {d e : Nat} (f : Vec d → Vec e) : Prop := ∀ x y, f (add x y) = add (f x) (f y)

theorem map_zero {d e : Nat} {f : Vec d → Vec e} (h : Additive f) : f (zero d) = zero e := by
  have he := h (zero d) (zero d)
  rwa [add_zero, add_self] at he

theorem dotRows_add {d n} (t : Tuple (Vec d) n) : Additive (dotRows t) := by
  induction n with
  | zero => intro x y; rfl
  | succ n ih =>
    rcases t with ⟨u,t⟩
    intro x y
    change (dot u (add x y), dotRows t (add x y)) = (dot u x ^^ dot u y, add (dotRows t x) (dotRows t y))
    rw [dot_add, ih t x y]

theorem represent_bit {n : Nat} (f : Vec n → Bool) (hf : ∀ x y, f (add x y) = (f x ^^ f y)) :
    ∃ u : Vec n, ∀ x, f x = dot u x := by
  induction n with
  | zero =>
    refine ⟨(), ?_⟩
    intro x; cases x
    have h := hf () ()
    change f () = (f () ^^ f ()) at h
    simpa using h
  | succ n ih =>
    let g (x : Vec n) := f (false,x)
    obtain ⟨u, hu⟩ := ih g (by intro x y; exact hf (false,x) (false,y))
    refine ⟨(f (true,zero n), u), ?_⟩
    intro x; rcases x with ⟨b,x⟩
    cases b
    · simpa [dot, g] using hu x
    · have h := hf (true,zero n) (false,x)
      change f (true,add (zero n) x) = (f (true,zero n) ^^ f (false,x)) at h
      rw [zero_add] at h
      change f (true,x) = (f (true,zero n) && true ^^ dot u x)
      simpa [g, ← hu x] using h

theorem represent_rows {d n} (f : Vec d → Vec n) (hf : Additive f) :
    ∃ t : Tuple (Vec d) n, ∀ x, dotRows t x = f x := by
  induction n with
  | zero =>
    refine ⟨(), fun x => ?_⟩
    have h : f x = () := by cases f x; rfl
    exact h.symm
  | succ n ih =>
    let g (x : Vec d) : Bool := (f x).1
    let k (x : Vec d) : Vec n := (f x).2
    obtain ⟨u, hu⟩ := represent_bit g (fun x y => congrArg (fun z : Vec (n+1) => z.1) (hf x y))
    obtain ⟨t, ht⟩ := ih k (fun x y => congrArg (fun z : Vec (n+1) => z.2) (hf x y))
    refine ⟨(u,t), fun x => ?_⟩
    change (dot u x, dotRows t x) = f x
    rw [← hu, ht]
    rfl

theorem kernel_embedding (d r : Nat) (f : Vec (d+r) → Vec r) (hf : Additive f) :
    ∃ e : Vec d → Vec (d+r), Additive e ∧ (∀ {x y}, e x = e y → x = y) ∧ ∀ x, f (e x) = zero r := by
  induction r with
  | zero =>
    refine ⟨id, fun _ _ => rfl, fun h => h, fun x => ?_⟩
    cases f x; rfl
  | succ r ih =>
    let g (x : Vec (d+r+1)) : Bool := (f x).1
    obtain ⟨u, hu⟩ := represent_bit g (fun x y => congrArg (fun z : Vec (r+1) => z.1) (hf x y))
    have huv : ∃ p : Vec (d+r) → Vec (d+r+1), Additive p ∧ (∀ {x y}, p x = p y → x = y) ∧
        ∀ x, dot u (p x) = false := by
      by_cases h : u = zero (d+r+1)
      · exact ⟨fun x => (false,x), fun _ _ => rfl,
          fun he => ((vec_cons_eq _ _ _ _).mp he).2, fun _ => h ▸ zero_dot _⟩
      · let s := split u h
        exact ⟨s.annihilate, s.ann_add, s.ann_inj, s.ann_dot⟩
    obtain ⟨p, hp, hpi, hpu⟩ := huv
    let tail (x : Vec (d+r)) : Vec r := (f (p x)).2
    have ht : Additive tail := by
      intro x y
      unfold tail
      rw [hp x y, hf]
      rfl
    obtain ⟨e, he, hei, hez⟩ := ih tail ht
    refine ⟨fun x => p (e x), ?_, fun h => hei (hpi h), ?_⟩
    · intro x y
      change p (e (add x y)) = add (p (e x)) (p (e y))
      rw [he x y, hp (e x) (e y)]
    · intro x
      have hfirst : (f (p (e x))).1 = false := (hu _).trans (hpu _)
      have hrest := hez x
      change (f (p (e x))).2 = zero r at hrest
      exact (vec_cons_eq _ _ _ _).mpr ⟨hfirst,hrest⟩

def spike {d} (u : Vec d) (z : Int) (v : Vec d) : Int := if v = u then z else 0

theorem transform_add {d} (a b : Vec d → Int) (x : Vec d) :
    transform (fun u => a u + b u) x = transform a x + transform b x := by
  simp only [transform, Int.add_mul, sum_add]

theorem transform_spike {d} (u x : Vec d) (z : Int) : transform (spike u z) x = z * χ u x := by
  unfold transform
  have h (v : Vec d) : spike u z v * χ v x = if v = u then z * χ v x else 0 := by
    unfold spike; split <;> simp_all
  simp only [h, sum_at]

def raw {d} (c : Int) : {n : Nat} → Tuple Int n → Tuple (Vec d) n → Vec d → Int
  | 0, _, _ => spike (zero d) c
  | n+1, (w,ws), (u,us) => fun v => @raw d c n ws us v + spike u (-w) v

theorem raw_correct {d n} (c : Int) (w : Tuple Int n) (t : Tuple (Vec d) n) (x : Vec d) :
    transform (raw c w t) x = c - total w + 2 * select w (dotRows t x) := by
  induction n with
  | zero => simp [raw, transform_spike, total, select]
  | succ n ih =>
    rcases w with ⟨a,w⟩
    rcases t with ⟨u,t⟩
    simp only [raw, transform_add, transform_spike, ih, total, select, dotRows, χ]
    cases dot u x <;> simp [sign, Int.mul_neg, Int.mul_one, Int.neg_neg] <;> omega

theorem raw_card {d n} (c : Int) (w : Tuple Int n) (t : Tuple (Vec d) n) :
    card (fun x => reduce3 (raw c w t x)) ≤ Int.ofNat n + 1 := by
  induction n with
  | zero =>
    have h (x : Vec d) : indicator (reduce3 (raw c w t x)) ≤ if x = zero d then 1 else 0 := by
      by_cases he : x = zero d
      · rw [if_pos he]
        unfold indicator; split <;> decide
      · simp [raw, spike, he, reduce3, indicator]
    have ht := sum_le d _ _ h
    rw [sum_at d (zero d) (fun _ => 1)] at ht
    exact ht
  | succ n ih =>
    rcases w with ⟨a,w⟩
    rcases t with ⟨u,t⟩
    have h (x : Vec d) : indicator (reduce3 (@raw d c (n+1) (a,w) (u,t) x)) ≤
        indicator (reduce3 (raw c w t x)) + (if x = u then 1 else 0) := by
      rw [raw]
      by_cases he : x = u
      · rw [if_pos he]
        unfold indicator; split <;> split <;> decide
      · simp [spike, he]
    have hi := sum_le d _ _ h
    rw [sum_add, sum_at d u (fun _ => 1)] at hi
    have hj := ih w t
    change card (fun x => reduce3 (@raw d c (n+1) (a,w) (u,t) x)) ≤ card (fun x => reduce3 (raw c w t x)) + 1 at hi
    change card (fun x => reduce3 (@raw d c (n+1) (a,w) (u,t) x)) ≤ (↑(n+1) : Int) + 1
    change card (fun x => reduce3 (raw c w t x)) ≤ (↑n : Int) + 1 at hj
    omega

def zeroSum {r n} (w : Tuple Int n) (t : Tuple (Vec n) r) (s : Vec n) : Prop :=
    s ≠ zero n ∧ dotRows t s = zero r ∧ select w s % 3 = 0

def allHaveZero (r n : Nat) : Prop := ∀ (w : Tuple Int n) (t : Tuple (Vec n) r), ∃ s, zeroSum w t s

theorem all_have_zero (r : Nat) (hr : r ≤ 17) : allHaveZero r (8+r) := by
  intro w t
  apply Classical.byContradiction
  intro hz
  obtain ⟨e,he,hei,hez⟩ := kernel_embedding 8 r (dotRows t) (dotRows_add t)
  obtain ⟨q,hq⟩ := represent_rows e he
  let a := fun x => reduce3 (raw (total w) w q x)
  have hmod (x : Vec 8) : transform a x % 3 = (2 * select w (e x)) % 3 := by
    rw [transform_mod_congr _ _ _ (fun u => reduce3_mod _), raw_correct, hq x]
    simp
  have ha : singleZero a := by
    intro x
    rw [hmod]
    constructor
    · intro h
      by_cases h' : x = zero 8
      · exact h'
      · exact False.elim (hz ⟨e x, fun hh => h' (hei (hh.trans (map_zero he).symm)), hez x, by omega⟩)
    · rintro rfl
      rw [map_zero he]
      have h0 {n} (w : Tuple Int n) : select w (zero n) = 0 := by
        induction n with
        | zero => rfl
        | succ n ih => rcases w with ⟨b,w⟩; simp [select, zero, ih]
      rw [h0]
      decide
  have h₁ := nu_eight_lower a (fun x => reduce3_bounds _) ha
  have h₂ := raw_card (total w) w q
  change card a ≤ (↑(8+r) : Int) + 1 at h₂
  omega

def mapTuple {α β : Type} (f : α → β) : {n : Nat} → Tuple α n → Tuple β n
  | 0, _ => ()
  | _+1, (x,xs) => (f x, mapTuple f xs)

private theorem dotRows_map {d e n} (f : Vec d → Vec e) (t : Tuple (Vec d) n)
    (x : Vec d) (y : Vec e) (h : ∀ u, dot (f u) y = dot u x) :
    dotRows (mapTuple f t) y = dotRows t x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases t with ⟨u,t⟩
    change (dot (f u) y, dotRows (mapTuple f t) y) = (dot u x, dotRows t x)
    rw [h, ih]

theorem all_have_zero_succ {r n} (h : allHaveZero r n) : allHaveZero r (n+1) := by
  intro w t
  obtain ⟨s, hs⟩ := h w.2 (mapTuple (fun v => v.2) t)
  refine ⟨(false,s), ?_, ?_, ?_⟩
  · intro h'
    exact hs.1 ((vec_cons_eq _ _ _ _).mp h').2
  · have hh := dotRows_map (fun v : Vec (n+1) => v.2) t (false,s) s (by
      intro u; rcases u with ⟨b,u⟩; simp [dot])
    exact hh.symm.trans hs.2.1
  · simpa [select] using hs.2.2

theorem monotone_all_have_zero {r n m} (h : n ≤ m) : allHaveZero r n → allHaveZero r m := by
  induction h with
  | refl => exact id
  | step h ih => exact fun hh => all_have_zero_succ (ih hh)

theorem pad_zero_free {r n} (w : Tuple Int n) (t : Tuple (Vec n) r)
    (h : ∀ s, ¬zeroSum w t s) : ∃ (w' : Tuple Int (n+1)) (t' : Tuple (Vec (n+1)) (r+1)), ∀ s, ¬zeroSum w' t' s := by
  refine ⟨(0,w), ((true,zero n), mapTuple (fun u => (false,u)) t), ?_⟩
  intro s hs
  rcases s with ⟨b,s⟩
  have hb : b = false := by
    have hh := (vec_cons_eq _ _ _ _).mp hs.2.1
    simpa [dot] using hh.1
  subst b
  apply h s
  refine ⟨fun e => hs.1 ((vec_cons_eq _ _ _ _).mpr ⟨rfl,e⟩), ?_, ?_⟩
  · have hh := ((vec_cons_eq _ _ _ _).mp hs.2.1).2
    have hh' := dotRows_map (e := n+1) (fun u : Vec n => (false,u)) t s (false,s) (by intro u; simp [dot])
    exact hh'.symm.trans hh
  · simpa [select] using hs.2.2

end Davenport
