import EPIPaperISexticOriginalCobleDVRFirstGenericMarkedHZeroAtSites
import EPIPaperISexticOriginalCobleDVRFirstGenericMarkedSectionsTransport

/-! The actual ten-mark atSites kernel is the native section space
on the literal first-family D(τ) open, over the same fractional
coefficient field and the same original marked product. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Scheme.Modules BiranII
open EPI.PolynomialJet EPI.ActualNativeExplicitScalarTop
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev L := FractionRing (PowerSeries K)
private abbrev V := originalCobleDVRFirstGenericOpen K v
private abbrev C (d m : ℕ) := (originalCobleDVRFirstMarkedPlaneTwist K v d m).restrict (V K v).ι
private abbrev M (d m : ℕ) := originalCobleDVRFirstGenericMarkedPlaneTwist K v d m
attribute [local instance] originalCobleDVRGenericPlaneGroundOver originalCobleDVRFirstGenericGroundOver

theorem original_coble_actual_generic_marked_atSites_sections_on_Dtau (d m : ℕ) :
    letI := actualNativeTopModule (originalCobleFirstGenericFieldScalars K v) (C K v d m)
    Nonempty (LinearMap.ker (BiranII.atSites (fun _ : Fin 10 => m) (originalCobleDVRGenericMarks K v) (d+1))
      ≃ₗ[L K] Γ(C K v d m,⊤)) := by
  let _ := actualNativeTopModule (originalCobleFirstGenericFieldScalars K v) (C K v d m)
  obtain ⟨e₀⟩ := original_coble_actual_generic_marked_product_hZero_atSites K v d m
  obtain ⟨e₁⟩ := original_coble_actual_generic_marked_sections_transport K v d m
  exact ⟨e₀.symm.trans e₁⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
