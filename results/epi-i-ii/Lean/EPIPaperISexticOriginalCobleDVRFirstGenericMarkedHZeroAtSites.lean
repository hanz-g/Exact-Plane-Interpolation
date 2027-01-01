import EPIPaperISexticOriginalCobleDVRFirstGenericMarkedNativeHZeroActual
import EPIPaperISexticOriginalCobleDVRGenericPlaneNativeWeightedJetKernel

/-! The actual original generic marked product sections are exactly
the original ten-label equal-weight atSites kernel over the literal
fraction field. Both the actual marked ideal direct image and the
same native weighted jet square are used; no geometric assumptions. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Scheme.Modules BiranII
open EPI.PolynomialJet
open scoped AlgebraicGeometry BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev L := FractionRing (PowerSeries K)
private abbrev X := OriginalCobleDVRFirstGenericBlowup K v
private abbrev P := OriginalCobleDVRGenericPlane K
private abbrev M (d m : ℕ) := originalCobleDVRFirstGenericMarkedPlaneTwist K v d m
attribute [local instance] originalCobleDVRGenericPlaneGroundOver originalCobleDVRFirstGenericGroundOver

theorem original_coble_actual_generic_marked_product_hZero_atSites (d m : ℕ) :
    Nonempty (Γ(M K v d m,⊤) ≃ₗ[L K]
      LinearMap.ker (BiranII.atSites (fun _ : Fin 10 => m) (originalCobleDVRGenericMarks K v) (d+1))) := by
  obtain ⟨e₀⟩ := original_coble_actual_generic_marked_product_native_hZero K v d m
  obtain ⟨e₁⟩ := original_coble_actual_generic_marked_weighted_jet_kernel K v d (fun _ => m)
  exact ⟨e₀.trans e₁⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
