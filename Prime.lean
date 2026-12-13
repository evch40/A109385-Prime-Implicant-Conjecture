import Init

/-! Exact one-entry variations of the number of maximal true faces.
    No symmetry, dimension bound or binate hypothesis is used. -/
namespace PrimeImplicants
open Classical
noncomputable section

abbrev Point (n : Nat) := Fin n → Bool
abbrev Face (n : Nat) := Fin n → Option Bool
abbrev Table (n : Nat) := Point n → Prop
variable {n : Nat}

def Has (C : Face n) (x : Point n) : Prop :=
  ∀ i b, C i = some b → x i = b

def Below (C D : Face n) : Prop :=
  ∀ i b, D i = some b → C i = some b

def Good (f : Table n) (C : Face n) : Prop := ∀ x, Has C x → f x

def Prime (f : Table n) (C : Face n) : Prop :=
  Good f C ∧ ∀ D, Below C D → Good f D → C = D

def add (f : Table n) (x : Point n) : Table n := fun y => f y ∨ y = x

def hull (C : Face n) (x : Point n) : Face n :=
  fun i => if C i = some (x i) then some (x i) else none

theorem mono {C D : Face n} (h : Below C D) {x : Point n} (hx : Has C x) :
    Has D x := fun i b e => hx i b (h i b e)

theorem hull_contains (C : Face n) (x : Point n) : Has (hull C x) x := by
  intro i b e
  unfold hull at e
  split at e <;> simp_all

theorem hull_above (C : Face n) (x : Point n) : Below C (hull C x) := by
  intro i b e
  unfold hull at e
  split at e <;> simp_all

theorem hull_least {C D : Face n} {x : Point n} (h : Below C D) (hx : Has D x) :
    Below (hull C x) D := by
  intro i b e
  simp [hull, hx i b e, h i b e]

/-- Any enlargement after inserting a single point must be the hull.
In particular a disappearing prime has exactly one possible parent. -/
theorem unique_parent {f : Table n} {C D : Face n} {x : Point n}
    (hx : ¬ f x) (p : Prime f C) (h : Below C D)
    (g : Good (add f x) D) (e : C ≠ D) : D = hull C x := by
  have inside : Has D x := by
    apply Classical.byContradiction
    intro no
    exact e (p.2 D h fun y hy => (g y hy).resolve_right (fun eq => no (eq ▸ hy)))
  have outside : ¬ Has C x := fun t => hx (p.1 x t)
  unfold Has at outside
  obtain ⟨i, hi⟩ := Classical.not_forall.mp outside
  obtain ⟨b, hb⟩ := Classical.not_forall.mp hi
  have hi := (Classical.not_imp.mp hb).1
  have ne := (Classical.not_imp.mp hb).2
  let E : Face n := fun j => if j = i then some b else D j
  have small : Below C E := by
    intro j a ha
    by_cases eq : j = i
    · subst j
      simpa [E, hi] using ha
    · exact h j a (by simpa [E, eq] using ha)
  have ok : Good f E := by
    intro y hy
    have yy := hy i b (by simp [E])
    have sub : Below E D := by
      intro j a ha
      by_cases eq : j = i
      · subst j
        simp [E, ← hi, h i a ha]
      · simp [E, eq, ha]
    exact (g y (mono sub hy)).resolve_right (by intro r; subst y; contradiction)
  have same := p.2 E small ok
  funext j
  by_cases eq : j = i
  · subst j
    have di : D i = none := by
      cases hd : D i with
      | none => rfl
      | some a =>
        have ha := h i a hd
        rw [hi] at ha
        exact False.elim (ne ((inside i a hd).trans (Option.some.inj ha).symm))
    simp [di, hull, hi, Ne.symm ne]
  · have cj : C j = D j := by rw [same]; simp [E, eq]
    cases hd : D j with
    | none => simp [hull, cj, hd]
    | some a => simp [hull, cj, hd, inside j a hd]

theorem survives {f : Table n} {x : Point n} (hx : ¬ f x)
    {C : Face n} (p : Prime f C) :
    Prime (add f x) C ↔ ¬ Good (add f x) (hull C x) := by
  constructor
  · intro h g
    have eq := h.2 _ (hull_above C x) g
    apply hx
    apply p.1
    rw [eq]
    exact hull_contains C x
  · intro ng
    refine ⟨fun y hy => Or.inl (p.1 y hy), ?_⟩
    intro D h g
    apply Classical.byContradiction
    intro ne
    exact ng (unique_parent hx p h g ne ▸ g)

theorem new_iff {f : Table n} {x : Point n} (hx : ¬ f x)
    {C : Face n} (p : Prime (add f x) C) :
    ¬ Prime f C ↔ Has C x := by
  constructor
  · intro no
    apply Classical.byContradiction
    intro out
    apply no
    exact ⟨fun y hy => (p.1 y hy).resolve_right (fun e => out (e ▸ hy)),
      fun D h g => p.2 D h (fun y hy => Or.inl (g y hy))⟩
  · exact fun h q => hx (q.1 x h)

theorem lost_parent_prime {f : Table n} {x : Point n} (hx : ¬ f x)
    {C : Face n} (p : Prime f C) (g : Good (add f x) (hull C x)) :
    Prime (add f x) (hull C x) := by
  refine ⟨g, ?_⟩
  intro D h hd
  have sub : Below C D := fun i b e => hull_above C x i b (h i b e)
  have ne : C ≠ D := by
    intro eq
    have t := mono h (hull_contains C x)
    exact hx (p.1 x (eq.symm ▸ t))
  exact (unique_parent hx p sub hd ne).symm

def tally {α : Type} (xs : List α) (p : α → Prop) : Nat :=
  (xs.filter (fun x => decide (p x))).length

def score (cs : List (Face n)) (f : Table n) := tally cs (Prime f)
def gain (cs : List (Face n)) (f : Table n) (x : Point n) :=
  tally cs fun C => Prime (add f x) C ∧ Has C x
def loss (cs : List (Face n)) (f : Table n) (x : Point n) :=
  tally cs fun C => Prime f C ∧ Good (add f x) (hull C x)

theorem tally_cons {α : Type} (a : α) (xs : List α) (p : α → Prop) :
    tally (a :: xs) p = tally xs p + if p a then 1 else 0 := by
  by_cases h : p a <;> simp [tally, h]

/-- Exact variation under a flip from 0 to 1. Take cs to list all faces once
for the usual prime count. No subtraction truncated at zero. -/
theorem flip (cs : List (Face n)) (f : Table n) (x : Point n) (hx : ¬ f x) :
    score cs (add f x) + loss cs f x = score cs f + gain cs f x := by
  unfold score loss gain
  induction cs with
  | nil => rfl
  | cons C cs ih =>
    simp only [tally_cons]
    by_cases p : Prime f C
    · have out : ¬ Has C x := fun h => hx (p.1 x h)
      by_cases g : Good (add f x) (hull C x)
      · have np : ¬ Prime (add f x) C := fun q => (survives hx p).mp q g
        simp only [np, p, g, false_and, true_and, ite_true, ite_false]
        omega
      · have q := (survives hx p).mpr g
        simp only [p, q, g, out, true_and, ite_false, ite_true]
        omega
    · by_cases q : Prime (add f x) C
      · have h := (new_iff hx q).mp p
        simp only [p, q, h, true_and, false_and, ite_false, ite_true]
        omega
      · simp only [p, q, false_and, ite_false, Nat.add_zero]
        exact ih

def erase (f : Table n) (x : Point n) : Table n := fun y => f y ∧ y ≠ x

theorem add_erase {f : Table n} {x : Point n} (hx : f x) :
    add (erase f x) x = f := by
  funext y
  apply propext
  by_cases e : y = x
  · simp [add, e, hx]
  · simp [add, erase, e]

def Stable (cs : List (Face n)) (f : Table n) : Prop :=
  (∀ x, ¬ f x → gain cs f x < loss cs f x) ∧
  (∀ x, f x → loss cs (erase f x) x ≤ gain cs (erase f x) x)

theorem tally_cap {α : Type} (xs : List α) (p : α → Prop) :
    tally xs p ≤ xs.length := List.length_filter_le _ _

theorem insert_tally (xs : List (Point n)) (f : Table n) (x : Point n) (hx : ¬ f x) :
    tally xs f ≤ tally xs (add f x) ∧ (x ∈ xs → tally xs f < tally xs (add f x)) := by
  induction xs with
  | nil => simp [tally]
  | cons y ys ih =>
    rw [tally_cons, tally_cons, List.mem_cons]
    by_cases e : y = x
    · subst y
      have a : add f x x := Or.inr rfl
      simp only [hx, a, ite_true, ite_false]
      omega
    · have a : add f x y ↔ f y := by simp [add, e]
      simp only [a, Ne.symm e, false_or]
      exact ⟨Nat.add_le_add_right ih.1 _, fun h => Nat.add_lt_add_right (ih.2 h) _⟩

def potential (cs : List (Face n)) (xs : List (Point n)) (f : Table n) :=
  score cs f * (xs.length + 1) + tally xs f

theorem from_max {cs : List (Face n)} {xs : List (Point n)}
    (full : ∀ x, x ∈ xs) (f : Table n)
    (opt : ∀ g, potential cs xs g ≤ potential cs xs f) : Stable cs f := by
  constructor
  · intro x hx
    have eq := flip cs f x hx
    have h := (insert_tally xs f x hx).2 (full x)
    have o := opt (add f x)
    unfold potential at o
    apply Classical.byContradiction
    intro no
    have u : score cs f ≤ score cs (add f x) := by omega
    have := Nat.mul_le_mul_right (xs.length + 1) u
    omega
  · intro x hx
    have eq := flip cs (erase f x) x (fun h => h.2 rfl)
    rw [add_erase hx] at eq
    have o := opt (erase f x)
    unfold potential at o
    have cap := tally_cap xs f
    apply Classical.byContradiction
    intro no
    have u : score cs f + 1 ≤ score cs (erase f x) := by omega
    have a := Nat.mul_le_mul_right (xs.length + 1) u
    rw [Nat.add_mul, Nat.one_mul] at a
    omega

theorem maximize {α : Type} (v : α → Nat) (B : Nat) (bound : ∀ a, v a ≤ B)
    (a : α) : ∃ b, ∀ c, v c ≤ v b := by
  induction B with
  | zero => exact ⟨a, fun c => Nat.le_trans (bound c) (Nat.zero_le _)⟩
  | succ B ih =>
    by_cases h : ∃ b, v b = B + 1
    · obtain ⟨b,hb⟩ := h
      exact ⟨b, fun c => hb.symm ▸ bound c⟩
    · apply ih
      intro b
      have ne : v b ≠ B + 1 := fun e => h ⟨b,e⟩
      have := bound b
      omega

/-- It suffices to prove the bound on the two-sided stable tables. -/
theorem stable_reduction (cs : List (Face n)) (xs : List (Point n))
    (full : ∀ x, x ∈ xs) (K : Nat) :
    (∀ f, score cs f ≤ K) ↔ (∀ f, Stable cs f → score cs f ≤ K) := by
  refine ⟨fun h f _ => h f, ?_⟩
  intro h f
  have cap : ∀ g, potential cs xs g ≤ cs.length * (xs.length + 1) + xs.length :=
    fun g => Nat.add_le_add (Nat.mul_le_mul_right _ (tally_cap cs (Prime g))) (tally_cap xs g)
  obtain ⟨g, opt⟩ := maximize _ _ cap f
  have ok := h g (from_max full g opt)
  have o := opt f
  unfold potential at o
  have u := tally_cap xs g
  apply Classical.byContradiction
  intro no
  have a := Nat.mul_le_mul_right (xs.length + 1) (show score cs g + 1 ≤ score cs f by omega)
  rw [Nat.add_mul, Nat.one_mul] at a
  omega



def words {α : Type} (alphabet : List α) : (m : Nat) → List (Fin m → α)
  | 0 => [fun i => Fin.elim0 i]
  | m+1 => alphabet.flatMap fun a =>
    (words alphabet m).map (fun w => Fin.cases (motive := fun _ => α) a w)

theorem words_full {α : Type} {A : List α} (h : ∀ a, a ∈ A) (w : Fin n → α) :
    w ∈ words A n := by
  induction n with
  | zero =>
    simp only [words, List.mem_singleton]
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    rw [words, List.mem_flatMap]
    refine ⟨w 0, h _, List.mem_map.mpr ⟨fun i => w i.succ, ih _, ?_⟩⟩
    funext i
    cases i using Fin.cases with
    | zero => simp
    | succ i => simp

def distinct {α : Type} : List α → List α
  | [] => []
  | a :: as => if a ∈ distinct as then distinct as else a :: distinct as

theorem distinct_spec {α : Type} (l : List α) :
    (distinct l).Nodup ∧ ∀ a, a ∈ distinct l ↔ a ∈ l := by
  induction l with
  | nil => simp [distinct]
  | cons b l ih =>
    rw [distinct]
    split
    · next hb =>
      refine ⟨ih.1, ?_⟩
      intro a
      rw [List.mem_cons, ← ih.2]
      exact ⟨Or.inr, fun h => h.elim (fun e => e.symm ▸ hb) id⟩
    · next hb =>
      exact ⟨List.nodup_cons.mpr ⟨hb,ih.1⟩,fun a => by simp only [List.mem_cons, ih.2]⟩

def faces (m : Nat) : List (Face m) := distinct (words [none, some false, some true] m)
def points (m : Nat) : List (Point m) := distinct (words [false, true] m)

theorem faces_once (m : Nat) : (faces m).Nodup ∧ ∀ C, C ∈ faces m := by
  unfold faces
  refine ⟨(distinct_spec _).1, fun C => (distinct_spec _).2 C |>.mpr (words_full ?_ C)⟩
  intro a
  cases a with
  | none => simp
  | some b => cases b <;> simp

theorem points_full (x : Point n) : x ∈ points n := by
  unfold points
  apply (distinct_spec _).2 x |>.mpr
  apply words_full
  intro b
  cases b <;> simp

def wt (x : Point n) := tally (List.ofFn (fun i : Fin n => i)) (fun i => x i = true)
def Symmetric (f : Table n) := ∀ x y, wt x = wt y → (f x ↔ f y)
def count (f : Table n) := score (faces n) f

def ConjectureAt (m : Nat) := ∀ f : Table m, ∃ g : Table m, Symmetric g ∧ count f ≤ count g

/-- Exact reduction of symmetric domination to the stable family. -/
theorem reduce_to_stable (m : Nat) :
    ConjectureAt m ↔
    ∀ f : Table m, Stable (faces m) f → ∃ g : Table m, Symmetric g ∧ count f ≤ count g := by
  refine ⟨fun h f _ => h f, ?_⟩
  intro h
  let z : {g : Table m // Symmetric g} := ⟨fun _ => False, fun _ _ _ => Iff.rfl⟩
  obtain ⟨g, opt⟩ := maximize (fun a : {g : Table m // Symmetric g} => count a.val) (faces m).length
    (fun a => tally_cap (faces m) (Prime a.val)) z
  have upper : ∀ f : Table m, score (faces m) f ≤ count g.val := by
    apply (stable_reduction (faces m) (points m) points_full _).mpr
    intro f hf
    obtain ⟨b,hb,le⟩ := h f hf
    exact Nat.le_trans le (opt ⟨b,hb⟩)
  exact fun f => ⟨g.val,g.property,upper f⟩

end
end PrimeImplicants
#print axioms PrimeImplicants.reduce_to_stable
#print axioms PrimeImplicants.lost_parent_prime
