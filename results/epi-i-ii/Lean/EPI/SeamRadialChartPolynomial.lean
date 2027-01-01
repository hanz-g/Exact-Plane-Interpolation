import EPI.SeamRadialChartAxis

/-! The polynomial charts have exactly the radial base maps used by the strict transforms. -/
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
def chart (R : Type u) [CommRing R] (i : Fin 2) : SpecOf (Polys R) ⟶ Model R :=
  (Copies.specIso (polynomial R i).toRingEquiv).hom ≫ axis R i ≫ (reesIso (origin R)).hom

instance chart_open (R : Type u) [CommRing R] (i : Fin 2) :
    IsOpenImmersion (chart R i) := by unfold chart;infer_instance

theorem chart_project (R : Type u) [CommRing R] (i : Fin 2) :
    chart R i ≫ project R = Spec.map (CommRingCat.ofHom (polarMap (A:=R) i)) := by
  rw [chart,project,Category.assoc,Category.assoc]
  change _ ≫ _ ≫ toRelative (origin R) ≫ _ = _
  rw [relative_over,axis,contract,affineBlowupι_toSpecCoeff]
  change Spec.map (CommRingCat.ofHom (polynomial R i).toRingEquiv.toRingHom) ≫ _ = _
  rw [← Spec.map_comp,← CommRingCat.ofHom_comp,polynomial_coeff]

theorem chart_move (w : Fin 2 → R) (i : Fin 2) :
    chart R i ≫ project R ≫ (move w).hom = Spec.map (CommRingCat.ofHom (radial w i)) := by
  rw [← Category.assoc,chart_project]
  change _ ≫ Spec.map (CommRingCat.ofHom (atPoint w)) = _
  rw [← Spec.map_comp,← CommRingCat.ofHom_comp]
  rfl

theorem chart_cover (z : Model R) : ∃ i, z ∈ Set.range (chart R i) := by
  have t : (reesIso (origin R)).inv z ∈ ⨆ i, (axis R i).opensRange := by
    rw [axis_cover]
    trivial
  obtain ⟨i,x,h⟩ := TopologicalSpace.Opens.mem_iSup.mp t
  let e := Copies.specIso (polynomial R i).toRingEquiv
  refine ⟨i,e.inv x,?_⟩
  change (e.hom ≫ axis R i ≫ (reesIso (origin R)).hom) (e.inv x) = _
  rw [← Scheme.Hom.comp_apply,Iso.inv_hom_id_assoc,Scheme.Hom.comp_apply,h,
    ← Scheme.Hom.comp_apply,Iso.inv_hom_id]
  rfl

end
end EPI.Incidence.Coble.RadialChart
