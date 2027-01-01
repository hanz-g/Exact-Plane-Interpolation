import EPI.SeamMarkedPlaneSections

/-! Points separated by a unit difference yield disjoint sections over the whole base. -/
namespace EPI.Incidence.Coble.ProjectiveMarks
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.ProjCoordinates EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked hiding X
universe u
variable {R S : Type u} [CommRing R] [CommRing S]
variable {w v : Fin 2 → R} {W : Ten → Fin 2 → R}
def Apart (w v : Fin 2 → R) := ∃ i, IsUnit (v i - w i)

def Separated (W : Ten → Fin 2 → R) := _root_.Pairwise (fun j k => Apart (W j) (W k))

def delta (w : Fin 2 → R) (i : Fin 2) : MvPolynomial (Fin 2) R := X i - C (w i)

theorem evaluate (w v : Fin 2 → R) (i : Fin 2) :
    MvPolynomial.eval v (delta w i) = v i - w i := by simp [delta]

theorem disjoint_affine (h : Apart w v) :
    Disjoint (Set.range (atMark w)) (Set.range (atMark v)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ ⟨y,m⟩
  obtain ⟨i,t⟩ := h
  have d : delta w i ∈ (atMark w x).asIdeal := by
    change MvPolynomial.eval w (delta w i) ∈ x.asIdeal
    rw [evaluate,sub_self]
    exact x.asIdeal.zero_mem
  rw [← m] at d
  change MvPolynomial.eval v (delta w i) ∈ y.asIdeal at d
  rw [evaluate] at d
  exact y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ d t)

theorem disjoint (h : Apart w v) :
    Disjoint (Set.range (markedPoint w)) (Set.range (markedPoint v)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ ⟨y,m⟩
  have t : atMark v y = atMark w x := (front R).isOpenEmbedding.injective m
  exact Set.disjoint_left.mp (disjoint_affine h) (Set.mem_range_self _) ⟨y,t⟩

end
end EPI.Incidence.Coble.ProjectiveMarks
