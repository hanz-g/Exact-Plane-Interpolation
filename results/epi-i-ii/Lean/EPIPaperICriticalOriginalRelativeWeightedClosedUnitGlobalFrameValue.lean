import EPIPaperICriticalOriginalRelativeWeightedClosedTopFrameNaturality
import EPIPaperICriticalOriginalRelativeXZeroPowerUpstairsFrameOne
import EPIPaperICriticalOriginalRelativeX0NativeHomogeneousRatio
import EPIPaperICriticalOriginalRelativeClosedStructuralComposite
import EPISchemeNativeClosedFrameUnitScalarOfOne

/-! Exact all-H original closed frame value. The proof uses the true
upstairs X₀ power as a local unit and ring maps; it never constructs the
arbitrary-section dependent RightTop comparison. -/
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
namespace EPIPaperI.CriticalOriginalRelativeWeightedClosedUnitGlobalFrameValue
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeTwistFrame
open EPIPaperI.CriticalNativeUnitPullbackStructural
open EPIPaperI.CriticalProperRelativeGlue
open EPIPaperI.CriticalOriginalProperRelativeWeightedClosedSupport
open EPIPaperI.CriticalOriginalProperRelativeWeightedNativeClosedFrameMate
open EPIPaperI.CriticalOriginalProperRelativeWeightedClosedHomogeneousScalar
open EPIPaperI.CriticalOriginalProperRelativeWeightedHomogeneousNativeUnitTop
open EPIPaperI.CriticalOriginalProperRelativeWeightedHomogeneousNativeUnitX0
open EPIPaperI.CriticalOriginalRelativeWeightedClosedTopFrameNaturality
open EPIPaperI.CriticalOriginalRelativeXZeroPowerClosedScalarOne
open EPIPaperI.CriticalOriginalRelativeXZeroPowerUpstairsFrameOne
open EPIPaperI.CriticalOriginalRelativeX0NativeHomogeneousRatio
open EPIPaperI.CriticalOriginalRelativeClosedStructuralComposite
open EPISchemeNativeClosedFrameUnitScalarOfOne
set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_original_closed_unit_homogeneous_top_exact_value (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ)
    {D : ℕ} (H : planeGrading (Base k) D) :
    let π := originalRelativeTwoOpenProjection p hp
    let J := actualWeightedOnProperRelative p hp n
    let i := J.subschemeι
    let Z := J.subscheme
    let N := nativeUnit Z
    let M := (Scheme.Modules.pullback π).obj (Twist (Base k) (D : ℤ))
    let V := i ⁻¹ᵁ (⊤ : (originalRelativeTwoOpenGlued p hp).Opens)
    let r : (⊤ : Z.Opens) ⟶ V := homOfLE (Scheme.Hom.preimage_top i).ge
    (N.presheaf.map r.op).hom
        (((actual_proper_closed_twist_frame p hp n D).hom.app V).hom
          (((pullbackPushforwardAdjunction i).unit.app M).app ⊤
            (actual_homogeneous_native_pullAtTop p hp H))) =
      actual_original_closed_homogeneous_scalar p hp n H := by
  let Y := originalRelativeTwoOpenGlued p hp
  let π := originalRelativeTwoOpenProjection p hp
  let J := actualWeightedOnProperRelative p hp n
  let i := J.subschemeι
  let Z := J.subscheme
  let N := nativeUnit Z
  let U := XZeroOpen (Base k)
  let W : Y.Opens := π ⁻¹ᵁ U
  let L := Twist (Base k) (D : ℤ)
  let M := (Scheme.Modules.pullback π).obj L
  let η := (pullbackPushforwardAdjunction i).unit.app M
  let F := actual_proper_closed_twist_frame p hp n D
  let A : Z.Opens := i ⁻¹ᵁ W
  let rA : (⊤ : Z.Opens) ⟶ A :=
    homOfLE (original_proper_full_DVR_weighted_closed_preimage_X0_top p hp n).ge
  let ρA : Γ(N, A) →+ Γ(N, (⊤ : Z.Opens)) := (N.presheaf.map rA.op).hom
  let s := actual_homogeneous_native_pullAtTop p hp H
  let s₀ : Γ(M, W) := actual_X0_homogeneous_native_unit π (originalXZeroPower (k := k) D)
  let a : Γ(Y, W) := (π.app U).hom (xZeroScalar (Base k) H)
  let q : Γ(M, W) →+ Γ(N, A) := ((F.hom.app A).hom).comp ((η.app W).hom)
  let v : W ⟶ (⊤ : Y.Opens) := homOfLE le_top
  have hrestrict : (M.presheaf.map v.op).hom s = actual_X0_homogeneous_native_unit π H :=
    actual_homogeneous_native_pullAtTop_restrict_X0 p hp H
  have hratio : actual_X0_homogeneous_native_unit π H = a • s₀ :=
    actual_original_X0_native_pullback_ratio π H
  have hone : q s₀ = (1 : Γ(Z, A)) := actual_XZeroPower_upstairs_closed_X0_frame_one p hp n D
  have hloc : q (a • s₀) = (i.app W).hom a :=
    actual_native_closed_frame_scalar_of_one i M W F s₀ hone a
  have hscalar : ρA ((i.app W).hom a) = actual_original_closed_homogeneous_scalar p hp n H :=
    actual_original_closed_via_upstairs_homogeneous_scalar p hp n H
  have ht := actual_closed_frame_unit_top_eq_X0_restriction p hp n D s
  exact ht.trans ((congrArg (fun z : Γ(M, W) => ρA (q z)) (hrestrict.trans hratio)).trans
    ((congrArg ρA hloc).trans hscalar))

end
end EPIPaperI.CriticalOriginalRelativeWeightedClosedUnitGlobalFrameValue
