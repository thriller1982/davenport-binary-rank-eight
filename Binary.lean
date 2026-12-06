import Init

namespace Davenport

def Vec : Nat → Type
  | 0 => Unit
  | n + 1 => Bool × Vec n

theorem vec_cons_eq {n} (a b : Bool) (x y : Vec n) :
    @Eq (Vec (n+1)) (a,x) (b,y) ↔ a=b ∧ x=y := by
  change @Eq (Bool × Vec n) (a,x) (b,y) ↔ _
  simp

instance (n : Nat) : DecidableEq (Vec n) := by
  induction n with
  | zero => exact inferInstanceAs (DecidableEq Unit)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (DecidableEq (Bool × Vec n))

def zero : (n : Nat) → Vec n
  | 0 => ()
  | n + 1 => (false, zero n)

def add : {n : Nat} → Vec n → Vec n → Vec n
  | 0, _, _ => ()
  | _ + 1, (a, x), (b, y) => (a ^^ b, add x y)

def dot : {n : Nat} → Vec n → Vec n → Bool
  | 0, _, _ => false
  | _ + 1, (a, x), (b, y) => (a && b) ^^ dot x y

def sign : Bool → Int
  | false => 1
  | true => -1

def χ {n : Nat} (u x : Vec n) : Int := sign (dot u x)

@[simp] theorem add_zero {n} (x : Vec n) : add x (zero n) = x := by
  induction n with
  | zero => cases x; rfl
  | succ n ih =>
    rcases x with ⟨b, x⟩
    cases b <;> simp [add, zero, ih]

theorem add_comm {n} (x y : Vec n) : add x y = add y x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases x with ⟨a, x⟩
    rcases y with ⟨b, y⟩
    cases a <;> cases b <;> simp [add, ih]

@[simp] theorem zero_add {n} (x : Vec n) : add (zero n) x = x := by
  rw [add_comm, add_zero]

@[simp] theorem add_self {n} (x : Vec n) : add x x = zero n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases x with ⟨b, x⟩
    cases b <;> simp [add, zero, ih]

theorem add_assoc {n} (x y z : Vec n) : add (add x y) z = add x (add y z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases x with ⟨a, x⟩
    rcases y with ⟨b, y⟩
    rcases z with ⟨c, z⟩
    cases a <;> cases b <;> cases c <;> simp [add, ih]

theorem add_eq_zero {n} {x y : Vec n} : add x y = zero n ↔ x = y := by
  constructor
  · intro h
    have := congrArg (add x) h
    rw [← add_assoc, add_self, zero_add, add_zero] at this
    exact this.symm
  · rintro rfl
    exact add_self _

theorem dot_comm {n} (x y : Vec n) : dot x y = dot y x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases x with ⟨a, x⟩
    rcases y with ⟨b, y⟩
    cases a <;> cases b <;> simp [dot, ih]

@[simp] theorem dot_zero {n} (x : Vec n) : dot x (zero n) = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases x with ⟨b, x⟩
    cases b <;> simp [dot, zero, ih]

@[simp] theorem zero_dot {n} (x : Vec n) : dot (zero n) x = false := by
  rw [dot_comm, dot_zero]

theorem dot_add {n} (x y z : Vec n) : dot x (add y z) = (dot x y ^^ dot x z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases x with ⟨a, x⟩
    rcases y with ⟨b, y⟩
    rcases z with ⟨c, z⟩
    simp only [add, dot, ih]
    cases a <;> cases b <;> cases c <;> cases dot x y <;> cases dot x z <;> rfl

theorem add_dot {n} (x y z : Vec n) : dot (add x y) z = (dot x z ^^ dot y z) := by
  rw [dot_comm, dot_add, dot_comm z x, dot_comm z y]

theorem sign_xor (a b : Bool) : sign (a ^^ b) = sign a * sign b := by
  cases a <;> cases b <;> decide

theorem χ_mul {n} (u v x : Vec n) : χ (add u v) x = χ u x * χ v x := by
  simp only [χ, add_dot, sign_xor]

theorem χ_add {n} (u v x : Vec n) : χ u (add v x) = χ u v * χ u x := by
  simp only [χ, dot_add, sign_xor]

@[simp] theorem χ_zero {n} (u : Vec n) : χ u (zero n) = 1 := by simp [χ, sign]
@[simp] theorem zero_χ {n} (u : Vec n) : χ (zero n) u = 1 := by simp [χ, sign]

def sum : (n : Nat) → (Vec n → Int) → Int
  | 0, f => f ()
  | n + 1, f => sum n (fun x => f (false, x)) + sum n (fun x => f (true, x))

theorem sum_add (n) (f g : Vec n → Int) :
    sum n (fun x => f x + g x) = sum n f + sum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum, ih]; omega

theorem sum_mul (n) (f : Vec n → Int) (a : Int) :
    sum n (fun x => f x * a) = sum n f * a := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum, ih, Int.add_mul]

theorem mul_sum (n) (f : Vec n → Int) (a : Int) :
    sum n (fun x => a * f x) = a * sum n f := by
  simpa only [Int.mul_comm a] using sum_mul n f a

theorem sum_neg (n) (f : Vec n → Int) : sum n (fun x => -f x) = -sum n f := by
  simpa using sum_mul n f (-1)

theorem sum_sub (n) (f g : Vec n → Int) :
    sum n (fun x => f x - g x) = sum n f - sum n g := by
  simpa only [Int.sub_eq_add_neg, sum_neg] using sum_add n f (fun x => -g x)

theorem sum_const (n) (a : Int) : sum n (fun _ => a) = (2 : Int)^n * a := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    have h : (2 : Int) * a = a + a := by omega
    simp only [sum, ih, Int.pow_succ, Int.mul_assoc, h, Int.mul_add]

theorem sum_le (n) (f g : Vec n → Int) (h : ∀ x, f x ≤ g x) : sum n f ≤ sum n g := by
  induction n with
  | zero => exact h ()
  | succ n ih =>
    exact Int.add_le_add (ih _ _ (fun x => h (false, x))) (ih _ _ (fun x => h (true, x)))

theorem sum_swap (m n) (f : Vec m → Vec n → Int) :
    sum m (fun x => sum n (f x)) = sum n (fun y => sum m (fun x => f x y)) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [sum, ih, sum_add]

theorem sum_shift (n) (u : Vec n) (f : Vec n → Int) :
    sum n (fun x => f (add u x)) = sum n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases u with ⟨b, u⟩
    cases b
    · change sum n (fun x => f (false, add u x)) + sum n (fun x => f (true, add u x)) = _
      rw [ih u (fun x => f (false, x)), ih u (fun x => f (true, x))]
      rfl
    · change sum n (fun x => f (true, add u x)) + sum n (fun x => f (false, add u x)) = _
      rw [ih u (fun x => f (true, x)), ih u (fun x => f (false, x))]
      exact Int.add_comm _ _

theorem sum_at (n) (a : Vec n) (f : Vec n → Int) :
    sum n (fun x => if x = a then f x else 0) = f a := by
  induction n with
  | zero => simp [sum]; rfl
  | succ n ih =>
    rcases a with ⟨b, a⟩
    cases b
    · simp [sum, vec_cons_eq, ih, sum_const]
    · simp [sum, vec_cons_eq, ih, sum_const]

theorem sum_character (n) (u : Vec n) :
    sum n (χ u) = if u = zero n then (2 : Int)^n else 0 := by
  induction n with
  | zero => cases u; rfl
  | succ n ih =>
    rcases u with ⟨b, u⟩
    cases b
    · simp only [sum, χ, dot, Bool.false_and, Bool.false_xor]
      change sum n (χ u) + sum n (χ u) = _
      simp [ih, zero, vec_cons_eq, Int.pow_succ, Int.mul_comm (2 ^ n : Int) 2]
      split <;> omega
    · have h (x : Vec n) : @χ (n+1) (true, u) (true, x) = -χ u x := by
        change sign (true ^^ dot u x) = -sign (dot u x)
        cases dot u x <;> decide
      have h' (x : Vec n) : @χ (n+1) (true, u) (false, x) = χ u x := by
        simp [χ, dot]
      simp [sum, h, h', sum_neg, zero, vec_cons_eq]
      change sum n (χ u) + -sum n (χ u) = 0
      omega

theorem sum_character' (n) (x : Vec n) :
    sum n (fun u => χ u x) = if x = zero n then (2 : Int)^n else 0 := by
  simpa only [χ, dot_comm _ x] using sum_character n x

theorem sum_mod_congr (n) (f g : Vec n → Int) (m : Int)
    (h : ∀ x, f x % m = g x % m) : sum n f % m = sum n g % m := by
  induction n with
  | zero => exact h ()
  | succ n ih =>
    change (sum n (fun x => f (false,x)) + sum n (fun x => f (true,x))) % m =
      (sum n (fun x => g (false,x)) + sum n (fun x => g (true,x))) % m
    rw [Int.add_emod, Int.add_emod (sum n (fun x => g (false,x))),
      ih _ _ (fun x => h (false,x)), ih _ _ (fun x => h (true,x))]

theorem sum_ne (n) (a : Vec n) (f : Vec n → Int) :
    sum n (fun x => if x = a then 0 else f x) = sum n f - f a := by
  have h : (fun x => if x = a then 0 else f x) =
      (fun x => f x - (if x = a then f x else 0)) := by
    funext x
    split <;> simp_all
  rw [h, sum_sub, sum_at]

structure Split (n : Nat) (h : Vec (n+1)) where
  insert : Bool → Vec n → Vec (n+1)
  annihilate : Vec n → Vec (n+1)
  sum_insert : ∀ f : Vec (n+1) → Int,
    sum (n+1) f = sum n (fun x => f (insert false x)) + sum n (fun x => f (insert true x))
  shift_insert : ∀ b x, add h (insert b x) = insert (!b) x
  dual_insert : ∀ b x y, dot (insert b x) (annihilate y) = dot x y
  ann_zero : annihilate (zero n) = zero (n+1)
  ann_add : ∀ x y, annihilate (add x y) = add (annihilate x) (annihilate y)
  ann_inj : ∀ {x y}, annihilate x = annihilate y → x = y
  ann_dot : ∀ y, dot h (annihilate y) = false

def split {n : Nat} (h : Vec (n+1)) (hne : h ≠ zero (n+1)) : Split n h := by
  rcases h with ⟨b, h⟩
  cases b
  · cases n with
    | zero => cases h; exact False.elim (hne rfl)
    | succ n =>
      have h' : h ≠ zero (n+1) := by
        intro he
        apply hne
        simp [zero, vec_cons_eq, he]
      let s := split h h'
      refine ⟨fun b x => (x.1, s.insert b x.2), fun x => (x.1, s.annihilate x.2), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro f
        change sum (n+1) (fun x => f (false,x)) + sum (n+1) (fun x => f (true,x)) =
          (sum n (fun x => f (false,s.insert false x)) + sum n (fun x => f (true,s.insert false x))) +
          (sum n (fun x => f (false,s.insert true x)) + sum n (fun x => f (true,s.insert true x)))
        rw [s.sum_insert (fun x => f (false,x)), s.sum_insert (fun x => f (true,x))]
        omega
      · intro b x
        rcases x with ⟨c,x⟩
        change (false ^^ c, add h (s.insert b x)) = (c,s.insert (!b) x)
        simp [s.shift_insert]
      · intro b x y
        rcases x with ⟨c,x⟩
        rcases y with ⟨e,y⟩
        change ((c && e) ^^ dot (s.insert b x) (s.annihilate y)) = ((c && e) ^^ dot x y)
        rw [s.dual_insert]
      · simp [zero, s.ann_zero]
      · intro x y
        rcases x with ⟨c,x⟩
        rcases y with ⟨e,y⟩
        simp [add, s.ann_add]
      · intro x y e
        rcases x with ⟨c,x⟩
        rcases y with ⟨d,y⟩
        have hh := (vec_cons_eq _ _ _ _).mp e
        exact (vec_cons_eq _ _ _ _).mpr ⟨hh.1, s.ann_inj hh.2⟩
      · intro x
        rcases x with ⟨c,x⟩
        change ((false && c) ^^ dot h (s.annihilate x)) = false
        simp [s.ann_dot]
  · refine ⟨fun b x => (b, if b then add h x else x), fun y => (dot h y, y), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro f
      simp only [sum, Bool.false_eq_true, if_false, if_true]
      rw [sum_shift n h (fun x => f (true,x))]
    · intro b x
      have hh : add h (add h x) = x := by rw [← add_assoc, add_self, zero_add]
      cases b <;> simp [add, hh]
    · intro b x y
      cases b
      · simp [dot]
      · simp only [if_true, dot, Bool.true_and, add_dot]
        cases dot h y <;> cases dot x y <;> rfl
    · simp [zero, dot_zero]
    · intro x y
      simp [add, dot_add]
    · intro x y e
      exact ((vec_cons_eq _ _ _ _).mp e).2
    · intro y
      simp [dot]
termination_by n

end Davenport
