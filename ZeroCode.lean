import Endpoints

/-! Reformulate the extremal question using only projections of a binary code.
A word is counted when it is absent but all of its one-bit neighbors occur. -/
namespace PrimeImplicants.ZeroCode
open Classical Endpoints
noncomputable section
variable {n : Nat}

def Occurs (Z : Table n) (C : Face n) := ∃ y, Z y ∧ Has C y
def change (C : Face n) (i : Fin n) : Face n :=
  fun j => if j = i then (C i).map Bool.not else C j
def Hole (Z : Table n) (C : Face n) :=
  ¬ Occurs Z C ∧ ∀ i, C i ≠ none → Occurs Z (change C i)
def complement (Z : Table n) : Table n := fun x => ¬ Z x
def holes (Z : Table n) := tally (faces n) (Hole Z)

theorem absent (Z : Table n) (C : Face n) :
    Good (complement Z) C ↔ ¬ Occurs Z C := by
  constructor
  · rintro g ⟨y,hy,cy⟩
    exact g y cy hy
  · exact fun no y cy hy => no ⟨y,hy,cy⟩

theorem neighbors {Z : Table n} {C : Face n} (no : ¬ Occurs Z C)
    (i : Fin n) (fixed : C i ≠ none) :
    Occurs Z (relax C i) ↔ Occurs Z (change C i) := by
  constructor
  · rintro ⟨y,hy,cy⟩
    refine ⟨y,hy,?_⟩
    intro j b h
    by_cases e : j = i
    · subst j
      cases v : C i with
      | none => contradiction
      | some a =>
        have ne : y i ≠ a := by
          intro eq
          apply no
          refine ⟨y,hy,?_⟩
          intro k t kt
          by_cases ki : k = i
          · subst k; rw [v] at kt; exact eq.trans (Option.some.inj kt)
          · exact cy k t (by simp [relax,ki,kt])
        simp [change,v] at h
        cases a <;> cases yy : y i <;> simp_all
    · exact cy j b (by simpa [relax,change,e] using h)
  · rintro ⟨y,hy,cy⟩
    refine ⟨y,hy,?_⟩
    intro j b h
    by_cases e : j = i
    · simp [relax,e] at h
    · exact cy j b (by simpa [relax,change,e] using h)

theorem prime_hole (Z : Table n) (C : Face n) :
    Prime (complement Z) C ↔ Hole Z C := by
  rw [maximal,absent]
  simp only [Hole,absent,not_not]
  exact ⟨fun h => ⟨h.1,fun i e => (neighbors h.1 i e).mp (h.2 i e)⟩,
    fun h => ⟨h.1,fun i e => (neighbors h.1 i e).mpr (h.2 i e)⟩⟩

theorem score_eq (Z : Table n) : primeCount (complement Z) = holes Z := by
  rw [count_eq]
  have e : Prime (complement Z) = Hole Z :=
    funext fun C => propext (prime_hole Z C)
  unfold holes count score
  rw [e]

theorem double (Z : Table n) : complement (complement Z) = Z := by
  funext x
  simp [complement]

/-- A code is a counterexample precisely when it has too many holes.
The reverse implication produces a stable paired example. -/
theorem counterexample_iff (m : Nat) :
    symMax m ≠ allMax m ↔
    ∃ Z : Table m, Stable (faces m) (complement Z) ∧ Paired (complement Z) ∧
      symMax m < holes Z := by
  rw [Ne,exact_reduction]
  constructor
  · intro no
    apply Classical.byContradiction
    intro h
    apply no
    intro f st p
    apply Nat.le_of_not_gt
    intro gt
    apply h
    refine ⟨complement f,?_⟩
    rw [← score_eq,double]
    exact ⟨st,p,gt⟩
  · rintro ⟨Z,st,p,gt⟩ eq
    have le := eq (complement Z) st p
    rw [score_eq] at le
    exact Nat.not_le_of_gt gt le

/-- A zero x can be identified within the code by inspecting the fixed
positions of H alone. Two uninspected positions are available; for either
one, every one-bit error on the inspected positions is realized by a code
word reversing that extra bit. The two witnesses need not be the same. -/
def Diagnostic (Z : Table n) : Prop :=
  ∀ x, Z x → ∃ (H : Face n) (i j : Fin n),
    Has H x ∧ (∀ y, Z y → Has H y → y = x) ∧
    i ≠ j ∧ H i = none ∧ H j = none ∧
    ∀ k, H k ≠ none → ∀ t, t = i ∨ t = j →
      ∃ y, Z y ∧ Has (change H k) y ∧ y t ≠ x t

theorem diagnostic {Z : Table n} (p : Paired (complement Z)) : Diagnostic Z := by
  intro x hx
  obtain ⟨H,i,j,ne,fi,fj,inside,parent,pi,pj⟩ := p x (fun no => no hx)
  refine ⟨H,i,j,inside,fun y hy cy => (parent.1 y cy).resolve_left (fun no => no hy),
    ne,fi,fj,?_⟩
  intro k fixed t ht
  have ft : H t = none := ht.elim (fun e => e.symm ▸ fi) (fun e => e.symm ▸ fj)
  have pt : Prime (complement Z) (lock H x t) := by
    rcases ht with rfl | rfl
    · exact pi
    · exact pj
  have kt : k ≠ t := by intro e; subst k; contradiction
  obtain ⟨y,hy,cy⟩ := ((prime_hole Z _).mp pt).2 k (by simpa [lock,kt] using fixed)
  refine ⟨y,hy,?_,?_⟩
  · intro r b h
    by_cases rt : r = t
    · subst r; simp [change,Ne.symm kt,ft] at h
    · exact cy r b (by simpa [change,lock,rt,kt] using h)
  · have a := cy t (!x t) (by simp [change,Ne.symm kt,lock])
    simp [a]

theorem diagnostic_iff (Z : Table n) : Diagnostic Z ↔ Paired (complement Z) := by
  refine ⟨?_, diagnostic⟩
  intro d x no
  have hx : Z x := Classical.byContradiction no
  obtain ⟨H,i,j,inside,unique,ne,fi,fj,w⟩ := d x hx
  have error : ∀ k, H k ≠ none → ∀ t, t = i ∨ t = j →
      ∃ y, Z y ∧ Has (relax H k) y ∧ y t ≠ x t := by
    intro k hk t ht
    obtain ⟨y,hy,cy,e⟩ := w k hk t ht
    refine ⟨y,hy,?_,e⟩
    intro r b h
    by_cases a : r = k
    · simp [relax,a] at h
    · exact cy r b (by simpa [relax,change,a] using h)
  have parent : Prime (add (complement Z) x) H := by
    apply (maximal _ _).mpr
    constructor
    · intro y cy
      by_cases hy : Z y
      · exact Or.inr (unique y hy cy)
      · exact Or.inl hy
    · intro k hk g
      obtain ⟨y,hy,cy,e⟩ := error k hk i (Or.inl rfl)
      exact e (congrFun ((g y cy).resolve_left (fun a => a hy)) i)
  have side : ∀ t, t = i ∨ t = j → Prime (complement Z) (lock H x t) := by
    intro t ht
    have ft : H t = none := ht.elim (fun e => e.symm ▸ fi) (fun e => e.symm ▸ fj)
    apply (maximal _ _).mpr
    constructor
    · intro y cy hy
      have h : Has H y := by
        intro r b hr
        have rt : r ≠ t := by intro a; subst r; simp [ft] at hr
        exact cy r b (by simp [lock,rt,hr])
      have a := cy t (!x t) (by simp [lock])
      rw [unique y hy h] at a
      simp at a
    · intro k hk g
      by_cases e : k = t
      · subst k
        apply g x _ hx
        intro r b hr
        by_cases rt : r = t
        · simp [relax,rt] at hr
        · exact inside r b (by simpa [relax,lock,rt] using hr)
      · obtain ⟨y,hy,cy,diff⟩ := error k (by simpa [lock,e] using hk) t ht
        apply g y _ hy
        intro r b hr
        by_cases rt : r = t
        · subst r
          simp [relax,lock,Ne.symm e] at hr
          cases a : y t <;> cases b' : x t <;> simp_all
        · exact cy r b (by simpa [relax,lock,rt] using hr)
  exact ⟨H,i,j,ne,fi,fj,inside,parent,side i (Or.inl rfl),side j (Or.inr rfl)⟩

theorem disprove {Z : Table n} (gt : symMax n < holes Z) :
    symMax n ≠ allMax n := by
  let a := attained n (fun _ => True) ⟨fun _ => False,trivial⟩
  have le : primeCount (complement Z) ≤ allMax n := a.choose_spec.2 _ trivial
  rw [score_eq] at le
  exact Nat.ne_of_lt (Nat.lt_of_lt_of_le gt le)

theorem reduce_diagnostic (m : Nat) :
    symMax m = allMax m ↔ ∀ Z : Table m, Diagnostic Z → holes Z ≤ symMax m := by
  constructor
  · intro eq Z _
    exact Nat.le_of_not_gt (fun gt => disprove gt eq)
  · intro h
    apply Classical.byContradiction
    intro ne
    obtain ⟨Z,_,p,gt⟩ := (counterexample_iff m).mp ne
    exact Nat.not_le_of_gt gt (h Z (diagnostic p))

end
end PrimeImplicants.ZeroCode
#print axioms PrimeImplicants.ZeroCode.reduce_diagnostic
#print axioms PrimeImplicants.ZeroCode.disprove
#print axioms PrimeImplicants.ZeroCode.diagnostic_iff
