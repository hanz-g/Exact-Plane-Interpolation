import EPI.SeamRadialChartPrincipal

/-! The entire exceptional divisor and the chosen section both pull back to the radius with multiplicity one. -/
namespace EPI.Incidence.Coble.RadialChart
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
open TauCeti.AlgebraicGeometry
variable {R S : Type u} [CommRing R] [CommRing S]
variable {w v : Fin 2 → R} {W : Ten → Fin 2 → R}
variable {i k : Fin 2} {j l : Ten}
variable (d : Separated W) (L : ProjectiveMarks.Window W j) (i : Fin 2)
def radius : RingOf L i := restrictRing L i (X 0)

def slope : RingOf L i := restrictRing L i (X 1)

theorem entry_exceptional :
    (BlowCenter.exceptional W).comap (entry d L i) = sheaf (Ideal.span {radius L i}) := by
  rw [entry,comap_comp,upstairs_exceptional,← window_formula d L,← single_formula d L,
    ← comap_comp,← comap_comp,Category.assoc,restriction_base,comap_comp,
    single_pull,within,pull_spec,Ideal.map_span,Set.image_singleton]
  rfl

theorem entry_point :
    ((markedPoint (W j)).ker).comap (entry d L i ≫ down W) = sheaf (Ideal.span {radius L i}) := by
  have : IsClosedImmersion (atMark (W j) ≫ front R) := closed_point _
  rw [entry_down,comap_comp,comap_comp,markedPoint,pull_kernel,single_pull,
    within,pull_spec,Ideal.map_span,Set.image_singleton]
  rfl

end
end EPI.Incidence.Coble.RadialChart
