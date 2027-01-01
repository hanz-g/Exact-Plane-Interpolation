import EPIPaperISexticOriginalCobleOldEiActualWeightedCoefficientNegativeHom
import EPIActualNativeFramedHomCoefficientGluing

/-! The exact gluing-to-zero step of the manuscript weighted induction.
It acts on the actual native coefficient sheaf on the original whole
marked E_i, and on its literal affine-cover scalar data. The geometric
work still required is to identify a total section's local residue
vectors with these frames and verify their actual overlap equation. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
open EPI.ActualOpenDualFrame EPI.SchemeNativeCoverFrameCocycle
open EPI.ActualNativeFramedHomCoefficientGluing
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev Z (i : Fin 10) := originalCobleOldGammaExceptionalUnion K i
private abbrev j (i : Fin 10) := originalCobleOldGammaExceptionalUnionInclusion K i
private abbrev D (i : Fin 10) := originalCobleOldGammaTwiceExceptionalIdeal K i
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
private abbrev A (i : Fin 10) (t ell k : ℕ) :=
  originalCobleOldEiActualWeightedSource K i (t-ell) t k
private abbrev B (i : Fin 10) (n : ℤ) := originalCobleOldEiActualWeightedTarget K i n

theorem original_coble_weighted_lower_coefficients_zero_from_actual_frame_compatibility
    (i : Fin 10) (t ell k : ℕ) (n : ℤ) (h : ell < t)
    (eZ : O (Z K i) ≅ (pullback (j K i)).obj (D K i).sheaf)
    {ι : Type u} {C : ι → (E K i).Opens}
    (F : NativeCoverFrames C (nativeLinearHomModuleSheaf (A K i t ell k) (B K i n)))
    (hC : (⨆ a, C a) = ⊤) (c : ∀ a, Γ(E K i,C a))
    (hc : ActualNativeFrameCoefficientCompatibility F c) : ∀ a, c a = 0 :=
  native_Hom_frame_coefficients_zero_if_Hom_vanishes (A K i t ell k) (B K i n)
    F hC c hc (original_coble_actual_weighted_coefficient_Hom_zero_below_weight_t K i t ell k n h eZ)

end EPIPaperISexticProj.E0AlgebraicSpecialization
