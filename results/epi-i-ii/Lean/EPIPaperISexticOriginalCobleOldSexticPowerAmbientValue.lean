import EPIPaperISexticOriginalCobleOldDoubleProductSexticIso
import EPIPaperISexticOriginalCobleCubicSquareOldNativeCommonFrame
import EPIActualNativeFramedScalarAmbientValue
import EPIActualNativeDoubleProductAmbientCancellation

/-! The original eF common-inclusion map sends any actual old
physical nested-product section with included coefficient u^(2q)g^q
to α^q times the literal old O(varpi) frame, by αF=u²g.
This avoids an auxiliary regularity or frame-comparison hypothesis. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualNativeRegularProductPullback
open EPI.ActualNativeDoubleProductImage EPI.ActualNativeFramedScalarData
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev S := OriginalCobleGluedOldArm K
private abbrev π := originalCobleGluedOldProjection K
private abbrev J := originalCobleOldExceptionalIdeal K
private abbrev D := originalCobleStrictTransformIdeal K
private abbrev M (q n : ℕ) := originalCobleOldNativePulledTwistInt K ((n : ℤ)+((6*q : ℕ):ℤ))
private abbrev N (n : ℕ) := originalCobleOldNativePulledTwistInt K (n : ℤ)
private abbrev B (q n : ℕ) := product ((D K)^q) (product ((J K)^(2*q)) (M K q n))

theorem original_coble_old_sextic_power_ambient_value
    (q n : ℕ) (e : B K q n ≅ N K n)
    (he : e.hom≫originalCobleOldNativePulledSexticPower K q n =
      doubleProductι ((J K)^(2*q)) ((D K)^q) (M K q n))
    (V : (S K).Opens) (hV : V≤π K ⁻¹ᵁ originalCobleSexticPowerFrameOpen K 0)
    (α u g : Γ(S K,V))
    (hRes : α*originalCobleOldPulledSexticCoefficient K 0 V hV=u^2*g)
    (s : Γ(B K q n,V))
    (hS : (doubleProductι ((J K)^(2*q)) ((D K)^q) (M K q n)).app V s =
      (u^(2*q)*g^q) • ambientCompatibleFrameSection (M K q n) V
        (originalCoblePulledSexticPowerFramedData K (π K) q n 0 V hV).targetFrame) :
    e.hom.app V s = α^q • ambientCompatibleFrameSection (N K n) V
      (originalCoblePulledSexticPowerFramedData K (π K) q n 0 V hV).sourceFrame := by
  let c : Γ(S K,V) := (π K).appLE (originalCobleSexticPowerFrameOpen K 0) V hV
    (originalCoblePlaneSexticPowerChartCoefficient K q 0)
  let f := originalCobleOldNativePulledSexticPower K q n
  let d := originalCoblePulledSexticPowerFramedData K (π K) q n 0 V hV
  let t := ambientCompatibleFrameSection (N K n) V d.sourceFrame
  let w := ambientCompatibleFrameSection (M K q n) V d.targetFrame
  have hC : c=(originalCobleOldPulledSexticCoefficient K 0 V hV)^q := by
    change (π K).appLE (originalCobleSexticPowerFrameOpen K 0) V hV
      (originalCoblePlaneSexticCoefficient K 0 ^ q) = _
    exact (map_pow ((π K).appLE (originalCobleSexticPowerFrameOpen K 0) V hV).hom
      (originalCoblePlaneSexticCoefficient K 0) q).trans
      (congrArg (fun s => ((π K).appLE (originalCobleSexticPowerFrameOpen K 0) V hV s)^q)
        (originalCoblePlaneSexticCoefficient_eq_away K 0))
  have hEq : α^q*c=u^(2*q)*g^q := by
    calc
      _ = α^q*(originalCobleOldPulledSexticCoefficient K 0 V hV)^q := congrArg (α^q*·) hC
      _ = (α*originalCobleOldPulledSexticCoefficient K 0 V hV)^q := (mul_pow _ _ _).symm
      _ = (u^2*g)^q := congrArg (·^q) hRes
      _ = _ := (mul_pow _ _ _).trans (congrArg (·*g^q) (pow_mul u 2 q).symm)
  have hT : f.app V t=c•w := actual_native_framed_scalar_ambient_value f V c d
  exact actual_native_double_product_same_insertion_ambient_cancel ((J K)^(2*q)) ((D K)^q)
    (M K q n) (N K n) f e he V s t w (α^q) c
    (hS.trans (congrArg (fun z : Γ(S K,V) => z•w) hEq.symm)) hT

end EPIPaperISexticProj.E0AlgebraicSpecialization
