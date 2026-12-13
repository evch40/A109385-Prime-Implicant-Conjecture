import Prime
open Classical
namespace PrimeImplicants
noncomputable section
variable {n : Nat}

theorem pigeon {α β : Type} (xs : List α) (ys : List β) (u : α → β)
    (nd : xs.Nodup) (sub : ∀ a ∈ xs, u a ∈ ys) (big : ys.length < xs.length) :
    ∃ a ∈ xs, ∃ b ∈ xs, a ≠ b ∧ u a = u b := by
  apply Classical.byContradiction
  intro no
  have inj : ∀ a ∈ xs, ∀ b ∈ xs, u a = u b → a = b := by
    intro a ha b hb e
    exact Classical.byContradiction fun ne => no ⟨a,ha,b,hb,ne,e⟩
  have nm : (xs.map u).Nodup := by
    clear no sub big
    induction xs with
    | nil => simp
    | cons a l ih =>
      obtain ⟨na, nl⟩ := List.nodup_cons.mp nd
      rw [List.map_cons, List.nodup_cons]
      constructor
      · intro h
        obtain ⟨b,hb,e⟩ := List.mem_map.mp h
        exact na ((inj b (by simp [hb]) a (by simp) e) ▸ hb)
      · exact ih nl fun b hb c hc => inj b (by simp [hb]) c (by simp [hc])
  have h : xs.map u ⊆ ys := by
    intro y hy
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
    exact sub a ha
  have small := nm.length_le_of_subset h
  rw [List.length_map] at small
  omega

/-- Every hole of a stable table forces two distinct old primes to merge. -/
theorem collision {f : Table n} (x : Point n) (hx : ¬ f x) (strict : gain (faces n) f x < loss (faces n) f x) :
    ∃ C D : Face n, Prime f C ∧ Prime f D ∧ C ≠ D ∧
      hull C x = hull D x ∧ Prime (add f x) (hull C x) := by
  let sel := fun (p : Face n → Prop) => (faces n).filter fun C => decide (p C)
  have mem : ∀ (p : Face n → Prop) (C : Face n), C ∈ sel p ↔ p C := by
    intro p C
    simp [sel, (faces_once n).2 C]
  let L := sel (fun C => Prime f C ∧ Good (add f x) (hull C x))
  let G := sel (fun C => Prime (add f x) C ∧ Has C x)
  have hl : ∀ C ∈ L, Prime f C ∧ Good (add f x) (hull C x) :=
    fun C h => (mem _ C).mp h
  have nd : L.Nodup := List.Nodup.sublist (List.filter_sublist) (faces_once n).1
  have sub : ∀ C ∈ L, hull C x ∈ G := by
    intro C h
    obtain ⟨p,g⟩ := hl C h
    apply (mem _ _).mpr
    exact ⟨lost_parent_prime hx p g, hull_contains C x⟩
  obtain ⟨C,hc,D,hd,ne,e⟩ := pigeon L G (fun C => hull C x) nd sub strict
  exact ⟨C,D,(hl C hc).1,(hl D hd).1,ne,e,lost_parent_prime hx (hl C hc).1 (hl C hc).2⟩


def lock (D : Face n) (x : Point n) (i : Fin n) : Face n :=
  fun j => if j = i then some (!x i) else D j

theorem is_facet {f : Table n} {x : Point n} (hx : ¬ f x) {C : Face n}
    (p : Prime f C) (g : Good (add f x) (hull C x)) :
    ∃ i, hull C x i = none ∧ C = lock (hull C x) x i := by
  have out : ¬ Has C x := fun h => hx (p.1 x h)
  unfold Has at out
  obtain ⟨i,h⟩ := Classical.not_forall.mp out
  obtain ⟨b,hb⟩ := Classical.not_forall.mp h
  obtain ⟨hi,ne⟩ := Classical.not_imp.mp hb
  have e : b = !x i := by cases a : x i <;> cases b <;> simp_all
  have free : hull C x i = none := by simp [hull,hi,Ne.symm ne]
  refine ⟨i, free, p.2 _ ?_ ?_⟩
  · intro j b h
    by_cases eq : j = i
    · subst j
      simpa [hi,e,lock] using h
    · exact hull_above C x j b (by simpa [lock,eq] using h)
  · intro y hy
    have sub : Below (lock (hull C x) x i) (hull C x) := by
      intro j a ha
      by_cases eq : j = i
      · subst j; simp [free] at ha
      · simp [lock,eq,ha]
    apply (g y (mono sub hy)).resolve_right
    intro eq
    subst y
    have bad := hy i (!x i) (by simp [lock])
    simp at bad

def turn (x : Point n) (i : Fin n) : Point n := fun j => if j = i then !x j else x j

theorem turn_mem {x : Point n} {D : Face n} (h : Has D x) {i : Fin n}
    (e : D i = none) : Has D (turn x i) := by
  intro j b hj
  have ne : j ≠ i := by intro eq; subst j; simp [e] at hj
  simp [turn, ne, h j b hj]

def Corners (f : Table n) : Prop :=
  ∀ x, ¬ f x → ∃ i j : Fin n, i ≠ j ∧ f (turn x i) ∧ f (turn x j) ∧ f (turn (turn x i) j)

theorem stable_corners {f : Table n} (st : Stable (faces n) f) : Corners f := by
  intro x hx
  obtain ⟨C,D,pc,pd,ne,e,p⟩ := collision x hx (st.1 x hx)
  obtain ⟨i,fi,ci⟩ := is_facet hx pc p.1
  obtain ⟨j,fj,dj⟩ := is_facet hx pd (by rw [← e]; exact p.1)
  rw [← e] at fj dj
  have ij : i ≠ j := by intro eq; subst j; exact ne (ci.trans dj.symm)
  have yes : ∀ y, Has (hull C x) y → y ≠ x → f y :=
    fun y h no => (p.1 y h).resolve_right no
  have ti := turn_mem (hull_contains C x) fi
  have tj := turn_mem (hull_contains C x) fj
  refine ⟨i,j,ij,yes _ ti ?_,yes _ tj ?_,yes _ (turn_mem ti fj) ?_⟩
  · intro eq; have := congrFun eq i; simp [turn] at this
  · intro eq; have := congrFun eq j; simp [turn] at this
  · intro eq; have := congrFun eq i; simp [turn,ij] at this

theorem reduce_corners (m : Nat) :
    ConjectureAt m ↔
    ∀ f : Table m, Stable (faces m) f → Corners f →
      ∃ g : Table m, Symmetric g ∧ count f ≤ count g := by
  rw [reduce_to_stable]
  exact ⟨fun h f st _ => h f st, fun h f st => h f st (stable_corners st)⟩

/-- The two old primes are opposite-to-x facets in distinct directions
of the same face, whose unique false vertex is x. -/
def Paired (f : Table n) : Prop :=
  ∀ x, ¬ f x → ∃ (H : Face n) (i j : Fin n),
    i ≠ j ∧ H i = none ∧ H j = none ∧ Has H x ∧ Prime (add f x) H ∧
    Prime f (lock H x i) ∧ Prime f (lock H x j)

theorem paired_at {f : Table n} (x : Point n) (hx : ¬ f x)
    (strict : gain (faces n) f x < loss (faces n) f x) :
    ∃ (H : Face n) (i j : Fin n),
    i ≠ j ∧ H i = none ∧ H j = none ∧ Has H x ∧ Prime (add f x) H ∧
    Prime f (lock H x i) ∧ Prime f (lock H x j) := by
  obtain ⟨C,D,pc,pd,ne,e,p⟩ := collision x hx strict
  obtain ⟨i,fi,ci⟩ := is_facet hx pc p.1
  obtain ⟨j,fj,dj⟩ := is_facet hx pd (by rw [← e]; exact p.1)
  rw [← e] at fj dj
  have ij : i ≠ j := by intro eq; subst j; exact ne (ci.trans dj.symm)
  exact ⟨hull C x,i,j,ij,fi,fj,hull_contains C x,p,ci ▸ pc,dj ▸ pd⟩

/-- Saturation can preserve every original true entry. -/
theorem saturate (f : Table n) :
    ∃ g : Table n, (∀ x, f x → g x) ∧ count f ≤ count g ∧ Paired g := by
  let cs := faces n
  let xs := points n
  let F := {g : Table n // ∀ x, f x → g x}
  let start : F := ⟨f, fun _ h => h⟩
  have cap : ∀ g : F, potential cs xs g.val ≤ cs.length * (xs.length + 1) + xs.length :=
    fun g => Nat.add_le_add (Nat.mul_le_mul_right _ (tally_cap cs (Prime g.val))) (tally_cap xs g.val)
  obtain ⟨g, opt⟩ := maximize _ _ cap start
  refine ⟨g.val, g.property, ?_, ?_⟩
  · have o : potential cs xs f ≤ potential cs xs g.val := opt start
    change score cs f ≤ score cs g.val
    unfold potential at o
    have u := tally_cap xs g.val
    apply Classical.byContradiction
    intro no
    have a := Nat.mul_le_mul_right (xs.length + 1) (show score cs g.val + 1 ≤ score cs f by omega)
    rw [Nat.add_mul, Nat.one_mul] at a
    omega
  · intro x hx
    apply paired_at x hx
    have o : potential cs xs (add g.val x) ≤ potential cs xs g.val :=
      opt ⟨add g.val x,fun y hy => Or.inl (g.property y hy)⟩
    unfold potential at o
    have eq := flip cs g.val x hx
    have h := (insert_tally xs g.val x hx).2 (points_full x)
    change gain cs g.val x < loss cs g.val x
    apply Classical.byContradiction
    intro no
    have u : score cs g.val ≤ score cs (add g.val x) := by omega
    have := Nat.mul_le_mul_right (xs.length + 1) u
    omega

theorem reduce_paired (m : Nat) :
    ConjectureAt m ↔
    ∀ f : Table m, Paired f → ∃ g : Table m, Symmetric g ∧ count f ≤ count g := by
  refine ⟨fun h f _ => h f, ?_⟩
  intro h f
  obtain ⟨g,_,le,p⟩ := saturate f
  obtain ⟨a,sa,la⟩ := h g p
  exact ⟨a,sa,Nat.le_trans le la⟩

end
end PrimeImplicants
#print axioms PrimeImplicants.saturate
#print axioms PrimeImplicants.reduce_paired
#print axioms PrimeImplicants.collision
#print axioms PrimeImplicants.stable_corners
#print axioms PrimeImplicants.reduce_corners
