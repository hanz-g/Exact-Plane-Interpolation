import EPIPaperISexticOriginalCobleDVRSecondActualEulerFramedRank
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization.Literal
open EPIPaperISexticProj EPIPaperISexticProj.E0AlgebraicSpecialization OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
theorem literal_actual_fixed_Euler_family_Hom_rank_from_native_target_edges (d t h : ℕ)
    (b : TargetFrames K (originalCobleDVRActualEulerCechArc K)
      (originalCobleDVRSecondActualEulerProjection K) d)
    (hb : OriginalCobleWCanonicalEulerTargetTransitions b)
    (degree : (h : ℤ) = 6*(d : ℤ)+20*(t : ℤ)-38*((d/6 : ℕ) : ℤ)) :
    let v := originalCobleDVRActualEulerCechArc K
    let P := pullback (originalCobleDVRSecondCentralToGlobal K v) ⋙ pullback (originalCobleDVRSecondGlobalWToCentral K v)
    let A := P.obj (originalCobleDVRSecondExtendingSource K v t)
    let B := P.obj (originalCobleDVRSecondExtendingTarget K v d (d/6))
    letI := originalCobleExtensionWHomModule K v d t
    FiniteDimensional K (A ⟶ B) ∧ Module.finrank K (A ⟶ B) ≤ (h+1)*(d/6+1) :=
  original_coble_actual_Euler_W_Hom_finite_rank K d t h b hb degree
theorem literal_actual_fixed_Euler_family_generic_Hom_rank_from_native_target_edges
    (d t h : ℕ)
    (b : TargetFrames K (originalCobleDVRActualEulerCechArc K)
      (originalCobleDVRSecondActualEulerProjection K) d)
    (hb : OriginalCobleWCanonicalEulerTargetTransitions b)
    (degree : (h : ℤ) = 6*(d : ℤ)+20*(t : ℤ)-38*((d/6 : ℕ) : ℤ)) :
    let v := originalCobleDVRActualEulerCechArc K
    let U := (OriginalCobleDVRSecondGlobalRees K v).basicOpen
      (originalCobleDVRSecondGlobalParameter K v)
    let A := (originalCobleDVRSecondExtendingSource K v t).restrict U.ι
    let B := (originalCobleDVRSecondExtendingTarget K v d (d/6)).restrict U.ι
    letI := originalCobleExtendingGenericFractionModule K v d (d/6) t
    FiniteDimensional (FractionRing (PowerSeries K)) (A ⟶ B) ∧
      Module.finrank (FractionRing (PowerSeries K)) (A ⟶ B) ≤ (h+1)*(d/6+1) :=
  original_coble_actual_Euler_generic_Hom_finite_rank K d t h b hb degree

end EPIPaperISexticProj.E0AlgebraicSpecialization.Literal
