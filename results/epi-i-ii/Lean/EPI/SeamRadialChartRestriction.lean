import EPI.SeamRadialChartWindow

/-! Localizing both coordinate blowup charts gives cartesian squares and a cover of every marked window. -/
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
variable (L : ProjectiveMarks.Window W j) (i : Fin 2)
def restriction : SpecOf (RingOf L i) ⟶ Above L :=
  IsOpenImmersion.lift (compare L) _ (window_subset L i)

theorem restriction_compare :
    restriction L i ≫ compare L = within L i ≫ chart R i :=
  IsOpenImmersion.lift_fac _ _ _

instance restriction_open : IsOpenImmersion (restriction L i) := by
  have : IsOpenImmersion (restriction L i ≫ compare L) := by
    rw [restriction_compare]
    infer_instance
  exact IsOpenImmersion.of_comp _ (compare L)

theorem restriction_square :
    IsPullback (restriction L i) (within L i) (compare L) (chart R i) :=
  IsOpenImmersion.isPullback _ _ _ _ (restriction_compare L i).symm (window_preimage L i)

theorem restriction_range :
    Set.range (restriction L i) = compare L ⁻¹' Set.range (chart R i) :=
  over_range (restriction_square L i).flip

theorem directions (x : Above L) : ∃ i, x ∈ Set.range (restriction L i) := by
  obtain ⟨a,h⟩ := chart_cover (compare L x)
  exact ⟨a,by rw [restriction_range];exact h⟩

theorem restriction_base :
    restriction L i ≫ contract (radialIdeal L) ≫ basic L =
      within L i ≫ Spec.map (CommRingCat.ofHom (radial (W j) i)) := by
  rw [← compare_over,← Category.assoc,restriction_compare,Category.assoc,chart_move]

end
end EPI.Incidence.Coble.RadialChart
