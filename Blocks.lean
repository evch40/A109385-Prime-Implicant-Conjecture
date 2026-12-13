import Collision

/-! Disjointness of the neighborhoods used for the block counting bound. -/
namespace PrimeImplicants.Blocks
open Classical
noncomputable section
variable {n : Nat}

abbrev Mask (m : Nat) := Fin m → Prop

def cylinder (S : Mask n) (x : Point n) : Face n :=
  fun i => if S i then some (x i) else none

def forget (C : Face n) (i : Fin n) : Face n :=
  fun j => if j = i then none else C j

/-- A prime cannot fix strictly more positions than an implicant it
matches with at most one exception on the smaller support. -/
theorem separation {f : Table n} {C : Face n} {S : Mask n} {x : Point n}
    (p : Prime f C) (g : Good f (cylinder S x))
    (extra : ∃ j, ¬ S j ∧ C j ≠ none) (i : Fin n)
    (agree : ∀ j, S j → j ≠ i → C j = some (x j)) (fixed : S i → C i ≠ none) :
    False := by
  have below : Below C (forget C i) := by
    intro j b hj
    by_cases eq : j = i
    · simp [forget,eq] at hj
    · simpa [forget,eq] using hj
  have core : ∀ y, Has (forget C i) y → ∀ j, j ≠ i → ∀ b, C j = some b → y j = b :=
    fun y hy j ne b hb => hy j b (by simp [forget,ne,hb])
  by_cases e : Below C (cylinder S x)
  · have equal := p.2 _ e g
    obtain ⟨j,hj,ne⟩ := extra
    exact ne (by rw [equal]; simp [cylinder,hj])
  · have bad : ¬ (S i → C i = some (x i)) := by
      intro h
      apply e
      intro j b hj
      by_cases sj : S j
      · have a : C j = some (x j) := by
          by_cases r : j = i
          · subst j; exact h sj
          · exact agree j sj r
        simpa [cylinder,sj,a] using hj
      · simp [cylinder,sj] at hj
    obtain ⟨si,di⟩ := Classical.not_imp.mp bad
    have ff : Good f (forget C i) := by
      intro y hy
      by_cases yi : y i = x i
      · apply g
        intro j b hb
        by_cases sj : S j
        · simp only [cylinder,sj,ite_true,Option.some.injEq] at hb
          rw [← hb]
          by_cases je : j = i
          · subst j; exact yi
          · exact core y hy j je _ (agree j sj je)
        · simp [cylinder,sj] at hb
      · apply p.1
        intro j b hb
        by_cases je : j = i
        · subst j
          have bn : b ≠ x i := fun eq => di (eq ▸ hb)
          cases a : y i <;> cases t : x i <;> cases b <;> simp_all
        · exact core y hy j je _ hb
    have eq := congrFun (p.2 _ below ff) i
    exact fixed si (by simpa [forget] using eq)

structure Block (m : Nat) where
  pre : Mask m
  post : Mask m
  grows : ∀ i, pre i → post i

def Before (A B : Block n) : Prop := ∀ i, A.post i → B.pre i

/-- An active prefix admits a prime which fixes all earlier coordinates
at the prefix values and fixes at least one additional coordinate. -/
def Active (f : Table n) (A : Block n) (x : Point n) : Prop :=
  ∃ C, Prime f C ∧ (∀ i, A.pre i → C i = some (x i)) ∧
    ∃ j, ¬ A.pre j ∧ C j ≠ none

def Near (f : Table n) (A : Block n) (x : Point n) : Prop :=
  ∃ y, Good f (cylinder A.post y) ∧ ∃ i, ∀ j, j ≠ i → y j = x j

def Paid (f : Table n) (A : Block n) (x : Point n) := Active f A x ∧ Near f A x

theorem disjoint {f : Table n} {A B : Block n} (ab : Before A B) {x : Point n}
    (ha : Paid f A x) (hb : Paid f B x) : False := by
  obtain ⟨y,g,i,d⟩ := ha.2
  obtain ⟨C,p,e,j,hj,cj⟩ := hb.1
  exact separation p g ⟨j,fun h => hj (ab j h),cj⟩ i
    (fun t ht ne => by rw [e t (ab t ht),d t ne])
    (fun h => by simp [e i (ab i h)])

/-- Counting charges works for arbitrary input samples, even with repetitions. -/
theorem one_per_word (f : Table n) (bs : List (Block n)) (ord : bs.Pairwise Before)
    (x : Point n) : tally bs (fun b => Paid f b x) ≤ 1 := by
  induction bs with
  | nil => simp [tally]
  | cons b bs ih =>
    obtain ⟨h,o⟩ := List.pairwise_cons.mp ord
    rw [tally_cons]
    by_cases p : Paid f b x
    · have empty : tally bs (fun a => Paid f a x) = 0 := by
        unfold tally
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro a ha
        simp [show ¬Paid f a x from fun q => disjoint (h a ha) p q]
      simp [empty,p]
    · simpa [p] using ih o

def total {α : Type} (xs : List α) (w : α → Nat) := (xs.map w).sum

theorem total_cons {α : Type} (a : α) (l : List α) (w : α → Nat) :
    total (a :: l) w = w a + total l w := by simp [total]

theorem exchange (f : Table n) (bs : List (Block n)) (xs : List (Point n)) :
    total bs (fun b => tally xs (Paid f b)) =
    total xs (fun x => tally bs (fun b => Paid f b x)) := by
  induction bs with
  | nil =>
    induction xs with
    | nil => rfl
    | cons x xs ih => simpa [total_cons, tally, total] using ih
  | cons b bs ih =>
    rw [total_cons,ih]
    clear ih
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [tally_cons,total_cons] at ih ⊢
      omega

/-- Local integer inequalities can be added without any overlap penalty. -/
theorem block_bound (f : Table n) (bs : List (Block n)) (ord : bs.Pairwise Before)
    (xs : List (Point n)) (w : Block n → Nat) (D : Nat)
    (localBound : ∀ b ∈ bs, w b ≤ D * tally xs (Paid f b)) :
    total bs w ≤ D * xs.length := by
  have pay : total bs w ≤ D * total bs (fun b => tally xs (Paid f b)) := by
    clear ord
    induction bs with
    | nil => simp [total]
    | cons a l ih =>
      rw [total_cons,total_cons,Nat.mul_add]
      exact Nat.add_le_add (localBound a (by simp)) (ih (fun b hb => localBound b (by simp [hb])))
  rw [exchange] at pay
  apply Nat.le_trans pay
  apply Nat.mul_le_mul_left
  clear localBound pay
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    rw [total_cons,List.length_cons,Nat.add_comm xs.length]
    exact Nat.add_le_add (one_per_word f bs ord x) ih


def patch (A : Block n) (x y : Point n) : Point n :=
  fun i => if A.pre i then x i else y i

def projected (f : Table n) (A : Block n) (x : Point n) : Table n :=
  fun y => Good f (cylinder A.post (patch A x y))

def strip (A : Block n) (C : Face n) : Face n :=
  fun i => if A.pre i then none else C i

def restore (A : Block n) (x : Point n) (D : Face n) : Face n :=
  fun i => if A.pre i then some (x i) else D i

/-- Project by fixing the prefix and universally quantifying the suffix.
Keeping unused coordinates as free positions avoids a reindexing assumption. -/
theorem project_prime {f : Table n} {C : Face n} {A : Block n} {x : Point n}
    (p : Prime f C) (pre : ∀ i, A.pre i → C i = some (x i))
    (post : ∀ i, ¬ A.post i → C i = none) :
    Prime (projected f A x) (strip A C) := by
  constructor
  · intro y hy z hz
    apply p.1
    intro i b hb
    have hi : A.post i := Classical.byContradiction fun no => by
      rw [post i no] at hb
      contradiction
    have t := hz i (patch A x y i) (by simp [cylinder,hi])
    rw [t]
    by_cases a : A.pre i
    · simp [patch,a,Option.some.inj ((pre i a).symm.trans hb)]
    · simp [patch,a,hy i b (by simp [strip,a,hb])]
  · intro D sub g
    have old : Below C (restore A x D) := by
      intro i b hb
      by_cases a : A.pre i
      · simpa [restore,a,pre i a] using hb
      · have t := sub i b (by simpa [restore,a] using hb)
        simpa [strip,a] using t
    have truth : Good f (restore A x D) := by
      intro y hy
      have d : Has D y := by
        intro i b hb
        have hi := sub i b hb
        by_cases a : A.pre i
        · simp [strip,a] at hi
        · exact hy i b (by simp [restore,a,hb])
      apply g y d y
      intro i b hb
      by_cases a : A.pre i
      · simpa [cylinder,A.grows i a,patch,a,hy i (x i) (by simp [restore,a])] using hb
      · by_cases e : A.post i
        · simpa [cylinder,e,patch,a] using hb
        · simp [cylinder,e] at hb
    have eq := p.2 _ old truth
    funext i
    by_cases a : A.pre i
    · cases h : D i with
      | none => simp [strip,a]
      | some b => have t := sub i b h; simp [strip,a] at t
    · simpa [strip,a,restore] using congrFun eq i

theorem project_injective {C D : Face n} {A : Block n} {x : Point n}
    (hc : ∀ i, A.pre i → C i = some (x i))
    (hd : ∀ i, A.pre i → D i = some (x i)) (e : strip A C = strip A D) : C = D := by
  funext i
  by_cases h : A.pre i
  · rw [hc i h,hd i h]
  · simpa [strip,h] using congrFun e i

end
end PrimeImplicants.Blocks
#print axioms PrimeImplicants.Blocks.project_prime
#print axioms PrimeImplicants.Blocks.block_bound
