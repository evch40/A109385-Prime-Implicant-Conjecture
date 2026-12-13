import Blocks

namespace PrimeImplicants.Blocks
open Classical
noncomputable section
variable {n : Nat}

def Reached (f : Table n) (S : Mask n) (x : Point n) : Prop :=
  ∃ y, Good f (cylinder S y) ∧ ∃ i, ∀ j, j ≠ i → y j = x j

theorem reached_mono {S T : Mask n} (st : ∀ i, S i → T i)
    {f : Table n} {x : Point n} (h : Reached f S x) : Reached f T x := by
  obtain ⟨y,g,w⟩ := h
  refine ⟨y,?_,w⟩
  intro z hz
  apply g
  intro i b hb
  by_cases si : S i
  · exact hz i b (by simpa [cylinder,si,st i si] using hb)
  · simp [cylinder,si] at hb

theorem first_arrival {f : Table n} {A : Block n} {x : Point n}
    (h : Paid f A x) : Reached f A.post x ∧ ¬ Reached f A.pre x := by
  refine ⟨h.2,?_⟩
  rintro ⟨y,g,i,d⟩
  obtain ⟨C,p,e,j,hj,cj⟩ := h.1
  exact separation p g ⟨j,hj,cj⟩ i
    (fun t ht ne => by rw [e t ht,d t ne])
    (fun ht => by simp [e i ht])

theorem arrival_budget (f : Table n) (A : Block n) (xs : List (Point n)) :
    tally xs (Paid f A) + tally xs (Reached f A.pre) ≤ tally xs (Reached f A.post) := by
  induction xs with
  | nil => simp [tally]
  | cons x xs ih =>
    simp only [tally_cons]
    by_cases h : Paid f A x
    · obtain ⟨p,q⟩ := first_arrival h
      simp only [h,p,q,ite_true,ite_false]
      omega
    · by_cases q : Reached f A.pre x
      · have p := reached_mono A.grows q
        simp only [h,q,p,ite_true,ite_false]
        omega
      · simp only [h,q,ite_false]
        omega

/-- The four offsets give each interior index one premium payment.
Interior is the sum of the four subsums, each over one residue class. -/
theorem combine_offsets (mass b0 b1 b2 b3 budget : Nat)
    (h0 : 24*mass + 4*b0 ≤ 12*budget)
    (h1 : 24*mass + 4*b1 ≤ 12*budget)
    (h2 : 24*mass + 4*b2 ≤ 12*budget)
    (h3 : 24*mass + 4*b3 ≤ 12*budget) :
    24*mass + (b0+b1+b2+b3) ≤ 12*budget := by omega

theorem final_bound (mass interior edge primes width : Nat)
    (split : mass = interior + edge)
    (charge : 24*mass + interior ≤ 12*width)
    (convert : 25*primes ≤ 25*interior + 24*edge) :
    25*primes ≤ 12*width := by omega

end
end PrimeImplicants.Blocks
#print axioms PrimeImplicants.Blocks.arrival_budget
