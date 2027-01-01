import EPIPaperISexticOriginalCobleDVRFirstGenericMarkedNativeHZero
import EPIPaperISexticOriginalCobleDVRFirstGenericMarkedIdealDirectImage

/-! No remaining geometric direct-image premise: the actual original
first generic marked product H0 is the actual native weighted tuple
kernel on ten original generic marks over Frac K[[τ]]. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Scheme.Modules
open BiranII.NativeWeightedLineKernel
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] originalCobleDVRGenericPlaneGroundOver originalCobleDVRFirstGenericGroundOver
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev L := FractionRing (PowerSeries K)
private abbrev G := MvPolynomial.homogeneousSubmodule (Fin 3) (L K)
private abbrev T (d : ℕ) := Proj.twistingSheaf (G K) (d : ℤ)
private abbrev J (i : Fin 10) := (originalCobleDVRGenericProjectiveMark K v i).ker

theorem original_coble_actual_generic_marked_product_native_hZero (d m : ℕ) :
    Nonempty (Γ(originalCobleDVRFirstGenericMarkedPlaneTwist K v d m,⊤) ≃ₗ[L K]
      LinearMap.ker (nativeGroundWeightedTupleEval (L K) (Finset.univ : Finset (Fin 10))
        (J K v) (fun _ => m) (T K d))) := by
  obtain ⟨_,_,_,eH,_⟩ := original_Coble_actual_first_generic_marked_ideal_direct_image K v m
  exact original_coble_actual_generic_marked_product_hZero_of_direct_image K v d m eH

end EPIPaperISexticProj.E0AlgebraicSpecialization
