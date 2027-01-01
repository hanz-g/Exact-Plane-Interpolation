import EPIPaperISexticOriginalCobleGammaP20SignedInsertionFramed
import EPIActualNativeSameInclusionRegularProductFrame

/-! The original marked binary product and its signed P20^m
comparison select exactly the same frame on each true degree-one
affine open. This identifies any comparison satisfying the actual
inclusion equality, without asking for an overlap equality. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules EPI.ActualNativeRegularProductPullback
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev X := Proj (grade K)
private abbrev J := originalCobleGammaBinaryOldIdeal K
private abbrev H := originalCobleGammaP20TargetTwist K
private abbrev L := originalCobleGammaP20SourceTwist K
private abbrev O (Z : Scheme.{u}) : Z.Modules := SheafOfModules.unit Z.ringCatSheaf

theorem actual_original_Coble_Gamma_signed_product_same_inclusion_sends_frame
    (d m : ℕ) (e : product ((J K)^m) (H K d) ≅ L K d m)
    (he : e.hom ≫ originalCobleGammaP20PowerInsertion K d m = productι ((J K)^m) (H K d))
    (U : (X K).affineOpens) (f : Poly K) (hf : f ∈ grade K 1)
    (hU : U.val ≤ Proj.basicOpen (grade K) f) :
    let a := (originalCobleGammaJDegreeOneCoeff K U.val f hf hU)^m
    let b := originalCobleGammaP20SignedInsertionFramedCoefficient K d m U.val f hf hU
    ∃ eI : O U.val.toScheme ≅ (product ((J K)^m) (H K d)).restrict U.val.ι,
      eI.hom ≫ (restrictFunctor U.val.ι).map (productι ((J K)^m) (H K d)) =
        (O U.val.toScheme).globalSectionsSmul (U.val.topIso.inv a) ≫ b.targetFrame.hom ∧
      eI.hom ≫ (restrictFunctor U.val.ι).map e.hom = b.sourceFrame.hom := by
  let a := (originalCobleGammaJDegreeOneCoeff K U.val f hf hU)^m
  let b := originalCobleGammaP20SignedInsertionFramedCoefficient K d m U.val f hf hU
  have hP := original_Coble_Gamma_J_power_principal_on_actual_degree_one_chart K U f hf hU m
  exact actual_native_same_inclusion_sends_regular_product_frame ((J K)^m)
    (originalCobleGammaP20PowerInsertion K d m) e he U a hP.1 hP.2 b

end EPIPaperISexticProj.E0AlgebraicSpecialization
