import Transfer

namespace Davenport

def front (n : Nat) : (m : Nat) → Vec (n+m) → Vec m
  | 0, _ => ()
  | m+1, (b,x) => (b,front n m x)

def back (n : Nat) : (m : Nat) → Vec (n+m) → Vec n
  | 0, x => x
  | m+1, (_,x) => back n m x

theorem front_add (n m : Nat) : Additive (front n m) := by
  induction m with
  | zero => intro x y; rfl
  | succ m ih =>
    intro x y
    rcases x with ⟨b,x⟩
    rcases y with ⟨c,y⟩
    change (b ^^ c, front n m (add x y)) = (b ^^ c, add (front n m x) (front n m y))
    rw [ih]

theorem back_add (n m : Nat) : Additive (back n m) := by
  induction m with
  | zero => intro x y; rfl
  | succ m ih =>
    intro x y
    rcases x with ⟨b,x⟩
    rcases y with ⟨c,y⟩
    exact ih x y

theorem front_back_zero (n m : Nat) (x : Vec (n+m)) (h : front n m x = zero m)
    (h' : back n m x = zero n) : x = zero (n+m) := by
  induction m with
  | zero => exact h'
  | succ m ih =>
    rcases x with ⟨b,x⟩
    have hp := (vec_cons_eq _ _ _ _).mp h
    exact (vec_cons_eq _ _ _ _).mpr ⟨hp.1, ih x hp.2 h'⟩

def appendTuple {α : Type} {n : Nat} : {m : Nat} → Tuple α m → Tuple α n → Tuple α (n+m)
  | 0, _, y => y
  | _+1, (x,xs), y => (x, appendTuple xs y)

theorem select_append {n m} (a : Tuple Int m) (b : Tuple Int n) (s : Vec (n+m)) :
    select (appendTuple a b) s = select a (front n m s) + select b (back n m s) := by
  induction m with
  | zero => simp [appendTuple, select, back]
  | succ m ih =>
    rcases a with ⟨a,as⟩
    rcases s with ⟨c,s⟩
    change (if c then a else 0) + select (appendTuple as b) s =
      (if c then a else 0) + select as (front n m s) + select b (back n m s)
    rw [ih]
    omega

def bits : (n : Nat) → Nat → Vec n
  | 0, _ => ()
  | n+1, i => (i.testBit 0, bits n (i / 2))

def tupleOfList {α : Type} : (xs : List α) → Tuple α xs.length
  | [] => ()
  | x :: xs => (x, tupleOfList xs)

def decideAllVec : (n : Nat) → (p : Vec n → Prop) → [DecidablePred p] → Decidable (∀ x, p x)
  | 0, p, _ => decidable_of_iff (p ()) ⟨fun h x => by cases x; exact h, fun h => h ()⟩
  | n+1, p, _ =>
    letI := decideAllVec n (fun x => p (false,x))
    letI := decideAllVec n (fun x => p (true,x))
    decidable_of_iff ((∀ x, p (false,x)) ∧ ∀ x, p (true,x))
      ⟨fun h x => by rcases x with ⟨b,x⟩; cases b; exact h.1 x; exact h.2 x,
        fun h => ⟨fun x => h (false,x), fun x => h (true,x)⟩⟩

private def freeWeights : Tuple Int 7 := tupleOfList [-1,-1,-1,-1,-1,-1,1]
private def restWeights : Tuple Int 12 := tupleOfList [-1,-1,-1,-1,-1,-1,-1,-1,-1,1,1,1]
private def restRows : Tuple (Vec 7) 12 :=
  tupleOfList ([12,47,62,57,27,3,52,30,41,85,102,115].map (bits 7))

private theorem base_labels : ∀ x : Vec 7,
    (select freeWeights x + select restWeights (dotRows restRows x)) % 3 = 0 ↔ x = zero 7 := by
  letI := decideAllVec 7 (fun x => (select freeWeights x + select restWeights (dotRows restRows x)) % 3 = 0 ↔ x = zero 7)
  decide

theorem base_witness : ∃ w : Tuple Int 19, ∃ t : Tuple (Vec 19) 12, ∀ s, ¬zeroSum w t s := by
  let f (s : Vec (12+7)) := add (dotRows restRows (front 12 7 s)) (back 12 7 s)
  have hf : Additive f := by
    intro x y
    unfold f
    rw [front_add, back_add, dotRows_add]
    generalize dotRows restRows (front 12 7 x) = a
    generalize dotRows restRows (front 12 7 y) = b
    generalize back 12 7 x = c
    generalize back 12 7 y = d
    simp only [add_assoc]
    rw [← add_assoc b c d, add_comm b c, add_assoc c b d]
  obtain ⟨t, ht⟩ := represent_rows f hf
  refine ⟨appendTuple freeWeights restWeights, t, fun s hs => ?_⟩
  have he := hs.2.1
  rw [ht] at he
  change add (dotRows restRows (front 12 7 s)) (back 12 7 s) = zero 12 at he
  have hback := (add_eq_zero.mp he).symm
  have hh := hs.2.2
  rw [select_append, hback] at hh
  have hfront := (base_labels _).mp hh
  rw [hfront, map_zero (dotRows_add restRows)] at hback
  exact hs.1 (front_back_zero 12 7 s hfront hback)

theorem padded_witness (k : Nat) : ∃ w : Tuple Int (19+k), ∃ t : Tuple (Vec (19+k)) (12+k),
    ∀ s, ¬zeroSum w t s := by
  induction k with
  | zero => exact base_witness
  | succ k ih =>
    obtain ⟨w,t,ht⟩ := ih
    exact pad_zero_free w t ht

def isDavenport (r d : Nat) : Prop := allHaveZero r d ∧ ∀ n, allHaveZero r n → d ≤ n

theorem davenport_exact (r : Nat) (hmin : 12 ≤ r) (hmax : r ≤ 17) : isDavenport r (r+8) := by
  constructor
  · rw [Nat.add_comm r 8]
    exact all_have_zero r hmax
  · intro n hn
    by_cases h : r+8 ≤ n
    · exact h
    · have h₁ : n ≤ r+7 := by omega
      have h₂ : (r+7) = 19 + (r-12) := by omega
      have hall := monotone_all_have_zero h₁ hn
      rw [h₂] at hall
      let k := r-12
      have h₃ : r = 12 + k := by unfold k; omega
      have hk : allHaveZero r (19+k) := hall
      have hh : allHaveZero (12+k) (19+k) := h₃ ▸ hk
      obtain ⟨w,t,ht⟩ := padded_witness k
      obtain ⟨s,hs⟩ := hh w t
      exact False.elim (ht s hs)

end Davenport
