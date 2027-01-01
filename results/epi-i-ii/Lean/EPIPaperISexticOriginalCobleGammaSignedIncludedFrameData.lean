import EPIActualNativeIncludedFrameData
import EPIPaperISexticOriginalCobleGammaSignedInsertionTopInjective

/-! Package each already genuine signed Gamma chart once, before
specifying a chosen frame of the native product or a global comparison.
The product inclusion, inserted P20 power and chart frame are unchanged. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory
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

def originalCobleGammaSignedNativeIncludedFrameData
    (d m : ℕ) (U : (X K).affineOpens) (f : Poly K) (hf : f ∈ grade K 1)
    (hU : U.val ≤ Proj.basicOpen (grade K) f) : EPI.NativeIncludedFrameData U.val.toScheme := by
  let T := U.val
  let R := restrictFunctor T.ι
  let b := originalCobleGammaP20SignedInsertionFramedCoefficient K d m T f hf hU
  exact
    { P := R.obj (product ((J K)^m) (H K d))
      L := R.obj (L K d m)
      H := R.obj (H K d)
      productInclusion := R.map (productι ((J K)^m) (H K d))
      signedInclusion := R.map (originalCobleGammaP20PowerInsertion K d m)
      sourceFrame := b.sourceFrame
      targetFrame := b.targetFrame
      scalar := T.topIso.inv ((originalCobleGammaJDegreeOneCoeff K T f hf hU)^m)
      coefficient := b.coefficient
      injectiveTop := original_Coble_Gamma_signed_insertion_restricted_top_injective K d m U f hf hU }

end EPIPaperISexticProj.E0AlgebraicSpecialization
