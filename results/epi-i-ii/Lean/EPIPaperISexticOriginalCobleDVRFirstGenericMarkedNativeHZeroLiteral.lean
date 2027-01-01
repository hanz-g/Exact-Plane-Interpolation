import EPIPaperISexticOriginalCobleDVRFirstGenericMarkedNativeHZero
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization.LiteralGenericNativeHZero
open AlgebraicGeometry CategoryTheory Scheme.Modules BiranII.NativeWeightedLineKernel
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] originalCobleDVRGenericPlaneGroundOver originalCobleDVRFirstGenericGroundOver
theorem literal_actual_generic_marked_product_hZero_of_direct_image
    (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
    (d m : ℕ)
    (eH : (pushforward (originalCobleDVRFirstGenericBlowupToPlane K v)).obj
        ((originalCobleDVRFirstGenericExceptionalIdeal K v)^m).sheaf ≅
      ((originalCobleDVRGenericProjectiveCenter K v)^m).sheaf) :
    Nonempty (Γ(originalCobleDVRFirstGenericMarkedPlaneTwist K v d m,⊤) ≃ₗ[FractionRing (PowerSeries K)]
      LinearMap.ker (nativeGroundWeightedTupleEval (FractionRing (PowerSeries K))
        (Finset.univ : Finset (Fin 10)) (fun i => (originalCobleDVRGenericProjectiveMark K v i).ker)
        (fun _ => m)
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 3) (FractionRing (PowerSeries K))) (d : ℤ)))) :=
  original_coble_actual_generic_marked_product_hZero_of_direct_image K v d m eH
end EPIPaperISexticProj.E0AlgebraicSpecialization.LiteralGenericNativeHZero
