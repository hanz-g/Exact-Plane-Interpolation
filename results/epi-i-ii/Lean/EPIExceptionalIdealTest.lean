import EPISectionThroughIdeal
import EPIActualSurfaceJetRows
import EPI.SeamExceptionalWeightEquation

/-! Any section twisted by the exceptional powers satisfies the chart tests. -/
namespace EPI.Incidence.Coble.Hartogs
open AlgebraicGeometry CategoryTheory Opposite
open EPI.Incidence.Marked hiding X
open ProjectiveMarks RadialChart TwoWeights Bridge ReesChange Smoothing
open BlowCenter EPIPaperI.CriticalProjectiveX0WeightFrame MvPolynomial EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open AlgebraicGeometry.Scheme.IdealSheafData ExceptionalWeight
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
variable {R : Type u} [CommRing R] {W : Ten → Fin 2 → R} {j : Ten}
variable (d : Separated W) (L : ProjectiveMarks.Window W j) (i : Fin 2) (n : Ten → ℕ)

theorem chart_weight :
    (ExceptionalWeight.weight W n).comap (RadialChart.entry d L i) = BlowCenter.sheaf (thick L i (n j)) := by
  rw [radial_weight d n L i,entry_exceptional]
  exact (ExceptionalWeight.power (radius L i) (n j)).symm

theorem sample_le : ExceptionalWeight.weight W n ≤ (sample d L i (n j)).ker := by
  rw [sample,Scheme.Hom.ker_comp,le_map_iff_comap_le,chart_weight,Scheme.Hom.ker_Spec_map,
    CommRingCat.hom_ofHom,Ideal.mk_ker]
  exact le_rfl

end
end EPI.Incidence.Coble.Hartogs
