import EPI.SeamRelativeCurveResult

/-! Each exceptional ideal is trivial off its specified section and equals the full exceptional ideal on any of its windows. -/
namespace EPI.Incidence.Coble.ExceptionalWeight
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.ProjCoordinates EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked hiding X
universe u
open EPI.Incidence.Coble.ProjectiveMarks
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.Incidence.Coble.BlowCenter EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.RadialChart
open EPI.Incidence.Coble.Hypersurface EPI.Incidence.Coble.Saturation
variable {R S : Type u} [CommRing R] [CommRing S]
variable {w v : Fin 2 → R} {W : Ten → Fin 2 → R}
variable {i k : Fin 2} {j l : Ten}
def point (W : Ten → Fin 2 → R) (j : Ten) :=
  (markedPoint (W j)).ker.comap (down W)

theorem avoid {X : Scheme.{u}} (g : X ⟶ Surface W)
    (h : ∀ x y, markedPoint (W j) y ≠ (g ≫ down W) x) : (point W j).comap g = 1 := by
  rw [point,← comap_comp,one_eq_top,comap_eq_top_iff]
  apply top_unique
  intro x _
  change (g ≫ down W) x ∉ ((markedPoint (W j)).ker.support : Set (Plane R))
  rw [Scheme.Hom.support_ker,(markedPoint (W j)).isClosedEmbedding.isClosed_range.closure_eq]
  rintro ⟨y,t⟩
  exact h x y t

theorem off (d : Separated W) (j : Ten) : (point W j).comap (plain W) = 1 := by
  apply avoid
  intro x y
  rw [plain_down]
  intro h
  have k : (outside W).ι x ∈ ((centre W).support : Set (Plane R)) := by
    rw [support d,Set.mem_iUnion]
    exact ⟨j,y,h⟩
  exact x.2 k

theorem other (d : Separated W) (L : ProjectiveMarks.Window W j) (i : Fin 2)
    (t : l ≠ j) : (point W l).comap (entry d L i) = 1 := by
  apply avoid
  intro x y
  rw [RadialChart.entry,Category.assoc,upstairs_down]
  intro h
  exact t ((hits_iff (k:=l) L y).mp ⟨(RadialChart.restriction L i ≫ contract (radialIdeal L)) x,h.symm⟩)

theorem same (d : Separated W) (L : ProjectiveMarks.Window W j) (i : Fin 2) :
    (point W j).comap (entry d L i) = (BlowCenter.exceptional W).comap (entry d L i) := by
  rw [point,← comap_comp,entry_point,entry_exceptional]

end
end EPI.Incidence.Coble.ExceptionalWeight
