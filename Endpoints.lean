import Collision

/-! Endpoint characterization of prime faces, with sets represented by
their membership bits. The two tests are lower-end deletion and upper-end
insertion, as in the A109385 statement. -/
namespace PrimeImplicants.Endpoints
open Classical
noncomputable section
variable {n : Nat}

def lo (C : Face n) : Point n := fun i => decide (C i = some true)
def hi (C : Face n) : Point n := fun i => decide (C i ≠ some false)
def sub (a b : Point n) := ∀ i, a i = true → b i = true
def encode (a b : Point n) : Face n :=
  fun i => if a i then some true else if b i then none else some false
def setBit (a : Point n) (i : Fin n) (v : Bool) : Point n :=
  fun j => if j = i then v else a j
def imp (f : Table n) (a b : Point n) :=
  sub a b ∧ ∀ y, sub y b → sub a y → f y
def test (f : Table n) (a b : Point n) :=
  imp f a b ∧ (∀ i, a i = true → ¬ imp f (setBit a i false) b) ∧
    ∀ i, b i = false → ¬ imp f a (setBit b i true)

theorem valid (C : Face n) : sub (lo C) (hi C) := by
  intro i
  simp [lo,hi]
  intro h
  simp [h]

theorem decode (C : Face n) : encode (lo C) (hi C) = C := by
  funext i
  cases e : C i with
  | none => simp [encode,lo,hi,e]
  | some v => cases v <;> simp [encode,lo,hi,e]

theorem inverse {a b : Point n} (h : sub a b) :
    lo (encode a b) = a ∧ hi (encode a b) = b := by
  constructor <;> funext i <;> have r := h i <;>
    cases u : a i <;> cases v : b i <;> simp_all [lo,hi,encode]

theorem inside (C : Face n) (y : Point n) :
    Has C y ↔ sub y (hi C) ∧ sub (lo C) y := by
  constructor
  · intro h
    constructor
    · intro i e
      simp [hi]
      intro eq
      have := h i _ eq
      simp [e] at this
    · intro i e
      exact h i true (by simpa [lo] using e)
  · rintro ⟨h,g⟩ i b hb
    cases b with
    | true => exact g i (by simp [lo,hb])
    | false =>
      have t := h i
      simp [hi,hb] at t
      exact t

theorem good_iff (f : Table n) (C : Face n) :
    Good f C ↔ imp f (lo C) (hi C) := by
  exact ⟨fun h => ⟨valid C,fun y a b => h y ((inside C y).mpr ⟨a,b⟩)⟩,
    fun h y m => h.2 y ((inside C y).mp m).1 ((inside C y).mp m).2⟩

def relax (C : Face n) (i : Fin n) : Face n :=
  fun j => if j = i then none else C j

theorem maximal (f : Table n) (C : Face n) :
    Prime f C ↔ Good f C ∧ ∀ i, C i ≠ none → ¬ Good f (relax C i) := by
  constructor
  · intro p
    refine ⟨p.1, ?_⟩
    intro i e g
    have below : Below C (relax C i) := by
      intro j b hj
      by_cases je : j = i <;> simp_all [relax]
    exact e (by simpa [relax] using congrFun (p.2 _ below g) i)
  · rintro ⟨g,h⟩
    refine ⟨g,?_⟩
    intro D subD gd
    funext i
    cases di : D i with
    | some b => exact subD i b di
    | none =>
      apply Classical.byContradiction
      intro ne
      apply h i ne
      intro y hy
      apply gd y
      intro j b hj
      have je : j ≠ i := by intro eq; subst j; simp [di] at hj
      exact hy j b (by simp [relax,je,subD j b hj])

theorem relax_true {C : Face n} {i : Fin n} (h : C i = some true) :
    lo (relax C i) = setBit (lo C) i false ∧ hi (relax C i) = hi C := by
  constructor <;> funext j <;> by_cases e : j = i <;> simp [lo,hi,relax,setBit,e,h]

theorem relax_false {C : Face n} {i : Fin n} (h : C i = some false) :
    lo (relax C i) = lo C ∧ hi (relax C i) = setBit (hi C) i true := by
  constructor <;> funext j <;> by_cases e : j = i <;> simp [lo,hi,relax,setBit,e,h]

theorem prime_test (f : Table n) (C : Face n) :
    Prime f C ↔ test f (lo C) (hi C) := by
  rw [maximal,good_iff]
  constructor
  · rintro ⟨p,h⟩
    refine ⟨p,?_,?_⟩
    · intro i a
      have e : C i = some true := by simpa [lo] using a
      obtain ⟨l,u⟩ := relax_true e
      simpa only [good_iff,l,u] using h i (by simp [e])
    · intro i a
      have e : C i = some false := by simpa [hi] using a
      obtain ⟨l,u⟩ := relax_false e
      simpa only [good_iff,l,u] using h i (by simp [e])
  · rintro ⟨p,h,g⟩
    refine ⟨p,?_⟩
    intro i ne
    rw [good_iff]
    cases e : C i with
    | none => contradiction
    | some b =>
      cases b with
      | true =>
        obtain ⟨l,u⟩ := relax_true e
        rw [l,u]
        exact h i (by simp [lo,e])
      | false =>
        obtain ⟨l,u⟩ := relax_false e
        rw [l,u]
        exact g i (by simp [hi,e])

def pair (C : Face n) := (lo C, hi C)
def intervals (m : Nat) := (faces m).map pair

theorem intervals_spec (m : Nat) : (intervals m).Nodup ∧
    ∀ a b, (a,b) ∈ intervals m ↔ sub a b := by
  constructor
  · have nd := (faces_once m).1
    unfold intervals
    generalize faces m = l at *
    induction l with
    | nil => simp
    | cons C l ih =>
      obtain ⟨h,d⟩ := List.nodup_cons.mp nd
      rw [List.map_cons,List.nodup_cons]
      refine ⟨?_,ih d⟩
      intro e
      obtain ⟨D,hd,eq⟩ := List.mem_map.mp e
      have t := congrArg (fun p : Point m × Point m => encode p.1 p.2) eq
      simp only [pair,decode] at t
      exact h (t ▸ hd)
  · intro a b
    constructor
    · intro h
      obtain ⟨C,_,eq⟩ := List.mem_map.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact valid C
    · intro h
      obtain ⟨l,u⟩ := inverse h
      exact List.mem_map.mpr ⟨encode a b,(faces_once m).2 _,by simp [pair,l,u]⟩

def primeCount (f : Table n) := tally (intervals n) (fun p => test f p.1 p.2)

theorem count_eq (f : Table n) : primeCount f = count f := by
  unfold primeCount intervals count score
  generalize faces n = l
  induction l with
  | nil => rfl
  | cons C l ih =>
    rw [List.map_cons,tally_cons,tally_cons,ih]
    by_cases e : Prime f C
    · simp [pair,e,(prime_test f C).mp e]
    · have ne := mt (prime_test f C).mpr e
      simp [pair,e,ne]

theorem paired_endpoint_reduction (m : Nat) :
    (∀ f : Table m, ∃ g : Table m, Symmetric g ∧ primeCount f ≤ primeCount g) ↔
    (∀ f : Table m, Paired f → ∃ g : Table m, Symmetric g ∧ primeCount f ≤ primeCount g) := by
  simp only [count_eq]
  exact reduce_paired m

theorem attained (m : Nat) (P : Table m → Prop) (w : ∃ f, P f) :
    ∃ f : Table m, P f ∧ ∀ g, P g → primeCount g ≤ primeCount f := by
  obtain ⟨f,hf⟩ := w
  obtain ⟨best,h⟩ := maximize (fun a : {g : Table m // P g} => primeCount a.val)
    (intervals m).length (fun a => tally_cap (intervals m) (fun p => test a.val p.1 p.2)) ⟨f,hf⟩
  exact ⟨best.val,best.property,fun g hg => h ⟨g,hg⟩⟩

def allMax (m : Nat) := primeCount (attained m (fun _ => True) ⟨fun _ => False,trivial⟩).choose
def symMax (m : Nat) := primeCount (attained m Symmetric ⟨fun _ => False,fun _ _ _ => Iff.rfl⟩).choose

/-- The global maximum is attained by a table satisfying both restrictions at once. -/
theorem simultaneous (m : Nat) :
    ∃ f : Table m, Stable (faces m) f ∧ Paired f ∧ primeCount f = allMax m := by
  let cs := faces m
  let xs := points m
  have cap : ∀ f : Table m, potential cs xs f ≤ cs.length*(xs.length+1)+xs.length :=
    fun f => Nat.add_le_add (Nat.mul_le_mul_right _ (tally_cap cs (Prime f))) (tally_cap xs f)
  obtain ⟨f,h⟩ := maximize _ _ cap (fun _ => False)
  have stable := from_max points_full f h
  refine ⟨f,stable,fun x hx => paired_at x hx (stable.1 x hx),?_⟩
  let a := attained m (fun _ => True) ⟨fun _ => False,trivial⟩
  change primeCount f = primeCount a.choose
  apply Nat.le_antisymm (a.choose_spec.2 f trivial)
  rw [count_eq,count_eq]
  change score cs a.choose ≤ score cs f
  have o := h a.choose
  unfold potential at o
  have u := tally_cap xs f
  apply Classical.byContradiction
  intro no
  have l := Nat.mul_le_mul_right (xs.length+1)
    (show score cs f + 1 ≤ score cs a.choose by omega)
  rw [Nat.add_mul,Nat.one_mul] at l
  omega

theorem exact_reduction (m : Nat) :
    symMax m = allMax m ↔
    ∀ f : Table m, Stable (faces m) f → Paired f → primeCount f ≤ symMax m := by
  let a := attained m (fun _ => True) ⟨fun _ => False,trivial⟩
  let s := attained m Symmetric ⟨fun _ => False,fun _ _ _ => Iff.rfl⟩
  constructor
  · intro eq f _ _
    rw [eq]
    exact a.choose_spec.2 f trivial
  · intro bound
    obtain ⟨f,st,p,eq⟩ := simultaneous m
    exact Nat.le_antisymm (a.choose_spec.2 s.choose trivial) (eq ▸ bound f st p)

end
end PrimeImplicants.Endpoints
#print axioms PrimeImplicants.Endpoints.intervals_spec
#print axioms PrimeImplicants.Endpoints.exact_reduction
