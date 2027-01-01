import EPIPaperISexticOriginalCobleGammaP20SignedInsertionFramed

/-! Actual signed P20^m insertion on the native smaller open is
injective on Γ at top. No product sheaf occurs in the proof. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules EPI.ActualNativeFramedRange
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private theorem regular_in_actual_top_ring {X : Scheme.{u}} (U : X.Opens)
    {a : Γ(X,U)} (ha : IsRegular a) : IsRegular (U.topIso.inv a) := by
  apply (Commute.isRegular_iff (fun r => mul_comm (U.topIso.inv a) r)).mpr
  intro r t h
  apply (ConcreteCategory.bijective_of_isIso U.topIso.hom).1
  apply ha.left
  simpa only [map_mul,U.topIso.inv_hom_id_apply] using congrArg U.topIso.hom h

theorem original_Coble_Gamma_signed_insertion_restricted_top_injective
    (d m : ℕ) (U : (Proj (grade K)).affineOpens) (f : Poly K) (hf : f ∈ grade K 1)
    (hU : U.val ≤ Proj.basicOpen (grade K) f) :
    Function.Injective (((restrictFunctor U.val.ι).map
      (originalCobleGammaP20PowerInsertion K d m)).app ⊤) := by
  let T := U.val
  let a := (originalCobleGammaJDegreeOneCoeff K T f hf hU)^m
  let b := originalCobleGammaP20SignedInsertionFramedCoefficient K d m T f hf hU
  let q := (restrictFunctor T.ι).map (originalCobleGammaP20PowerInsertion K d m)
  have ha : IsRegular a :=
    (original_Coble_Gamma_J_power_principal_on_actual_degree_one_chart K U f hf hU m).1
  exact native_framed_app_injective q b.sourceFrame b.targetFrame
    (T.topIso.inv a) b.coefficient (regular_in_actual_top_ring T ha)

end EPIPaperISexticProj.E0AlgebraicSpecialization
