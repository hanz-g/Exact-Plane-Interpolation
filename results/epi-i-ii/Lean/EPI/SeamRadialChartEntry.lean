import EPI.SeamRadialChartRestriction

/-! The original radial map is now a chart of the marked surface. Each chart is smooth of relative dimension two. -/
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
def entry : SpecOf (RingOf L i) ⟶ Surface W := restriction L i ≫ upstairs d L

instance entry_open : IsOpenImmersion (entry d L i) := by
  unfold entry
  infer_instance

theorem entry_down :
    entry d L i ≫ down W =
      within L i ≫ Spec.map (CommRingCat.ofHom (radial (W j) i)) ≫ front R := by
  rw [entry,Category.assoc,upstairs_down,around,← Category.assoc,
    ← Category.assoc,Category.assoc (restriction L i),restriction_base,Category.assoc]

theorem radial_base (w : Fin 2 → R) :
    Spec.map (CommRingCat.ofHom (radial w i)) ≫ front R ≫ base R =
      Copies.projection R (Polys R) := by
  rw [front,ProjectiveMarks.base,inclusion_base,Copies.projection,← Spec.map_comp,← CommRingCat.ofHom_comp]
  have e : (radial w i).comp (algebraMap R (Polys R)) = algebraMap R (Polys R) :=
    RingHom.ext (fun x => radial_C w i x)
  rw [e]

theorem entry_family :
    entry d L i ≫ BlowCenter.family W = within L i ≫ Copies.projection R (Polys R) := by
  rw [BlowCenter.family,← Category.assoc,entry_down,Category.assoc,Category.assoc,radial_base]

theorem entry_smooth : SmoothOfRelativeDimension 2 (entry d L i ≫ BlowCenter.family W) := by
  rw [entry_family]
  have := ProperBridge.smooth_chart R 2
  exact inferInstanceAs (SmoothOfRelativeDimension (0+2) (within L i ≫ Copies.projection R (Polys R)))

end
end EPI.Incidence.Coble.RadialChart
