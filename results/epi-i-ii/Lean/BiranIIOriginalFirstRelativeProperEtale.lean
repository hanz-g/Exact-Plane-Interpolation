import BiranIIOriginalFirstCenterRelativeProper
import BiranIIOriginalFirstCenterChartEtaleFG

/-! The actual first family is proper over the actual parameter line
using properness of the given surface and only the original étale charts.
Its finite-generation argument is discharged internally. -/
namespace BiranII.OriginalFirstRelativeProperEtale
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterRelativeGlued BiranII.OriginalFirstGluedRelativeGraphSection
open BiranII.OriginalFirstCenterRelativeProper BiranII.OriginalFirstCenterChartEtaleFG
open BiranII.OriginalFirstCenterChartRees
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {k : Type u} [Field k] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable {ι : Type w} [Finite ι]
variable (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
variable (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
variable (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y) [∀ i, IsOpenImmersion (v i)]
variable (hv : ∀ i, v i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)
variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

theorem actual_original_first_glued_to_parameter_isProper_of_etale
    (hY : IsProper π)
    (coord : ∀ i, MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hEtale : ∀ i, Etale (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (coord i))))) :
    IsProper (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)) := by
  have H : ∀ i, (originalFirstCenterChartIdeal (v := v i) (π := π) (hv := hv i) (I := I)).FG := by
    intro i
    exact actual_original_first_chart_center_fg_of_etale_coordinates π (v i) (hv i) I
      (coord i) (hEtale i)
  exact actual_original_first_glued_to_parameter_isProper π p hbase A v hv I hI avoid owns H hY

end
end BiranII.OriginalFirstRelativeProperEtale
