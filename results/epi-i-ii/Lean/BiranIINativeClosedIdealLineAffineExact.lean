import BiranIINativeIdealLineMultiplication
import BiranIINativeProjectionPureFrame
import BiranIINativeSubopenFrameIso
import BiranIINativeClosedLineDiagramCore
import EPIActualNativePullbackFrameAmbientSection

/-! The actual evaluation row on a framed affine: the named native
tensor of a line with an arbitrary ideal, its actual multiplication,
and the genuine closed adjunction unit. No regularity of the ideal or
global surjectivity of evaluation is presumed. -/
namespace BiranII.NativeClosedIdealLineAffineExact
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenModuleFrame
open EPI.ActualNativePullbackSections EPI.ActualPullbackOpenFrame EPI.ActualNativePulledFrameUnit
open BiranII.NativeIdealLineMultiplication BiranII.NativeProjectionPureFrame
open BiranII.NativeSubopenFrameIso BiranII.NativeClosedLineDiagram
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_closed_ideal_line_affine_exact
    {X : Scheme.{u}} (I : X.IdealSheafData) (M : X.Modules) (U : X.affineOpens)
    (e : SheafOfModules.unit U.val.toScheme.ringCatSheaf ≅ M.restrict U.val.ι) :
    Function.Injective ((nativeIdealLineMultiplication I M).app U.val) ∧
    Function.Surjective ((nativePushPullLineUnit I.subschemeι M).app U.val) ∧
    Function.Exact ((nativeIdealLineMultiplication I M).app U.val)
      ((nativePushPullLineUnit I.subschemeι M).app U.val) := by
  let V := U.val
  let f := I.subschemeι
  let W := f ⁻¹ᵁ V
  let P := (pullback f).obj M
  let s := ambientCompatibleFrameSection M V e
  let t := actualNativePullSection f M V s
  let μ := (nativeIdealLineMultiplication I M).app V
  let β := (nativePushPullLineUnit f M).app V
  let a : Γ(X,V) → Γ(M,V) := fun r => r • s
  let b : Γ(I.sheaf,V) → Γ(siteTensor M I.sheaf,V) := fun r => pureSection M I.sheaf V s r
  let c : Γ(I.subscheme,W) → Γ(P,W) := fun r => r • t
  let ρ : Γ(X,V) →+* Γ(I.subscheme,W) := (f.app V).hom
  let j : Γ(I.sheaf,V) → Γ(X,V) := I.sheafι.app V
  have ha : Function.Bijective a := native_frame_top_bijective M V e
  have hb : Function.Bijective b := actual_native_pure_frame_section_bijective V M I.sheaf e
  have hc : Function.Bijective c := by
    have h := native_frame_top_bijective P W (pullbackOpenFrame f V M e)
    rw [actual_pullback_open_frame_ambient_section f V M e] at h
    exact h
  have hμ (z : Γ(I.sheaf,V)) : μ (b z) = a (j z) :=
    actual_native_ideal_line_mul_pure I M V s z
  have hβ (r : Γ(X,V)) : β (a r) = c (ρ r) :=
    actualNativePullSection_mul f M V r s
  have hc0 : c 0 = 0 := zero_smul _ _
  have hker (r : Γ(X,V)) : ρ r = 0 ↔ r ∈ I.sections V := by
    change r ∈ RingHom.ker (f.app V).hom ↔ _
    rw [I.ker_subschemeι_app U,I.sections_eq_ideal U]
  refine ⟨?_,?_,?_⟩
  · intro x y hxy
    obtain ⟨p,rfl⟩ := hb.surjective x
    obtain ⟨q,rfl⟩ := hb.surjective y
    apply congrArg b
    apply I.sheafι_app_injective V
    apply ha.injective
    exact (hμ p).symm.trans (hxy.trans (hμ q))
  · intro z
    obtain ⟨r,hr⟩ := hc.surjective z
    obtain ⟨d,hd⟩ := I.subschemeι_app_surjective U r
    exact ⟨a d,(hβ d).trans ((congrArg c hd).trans hr)⟩
  · intro y
    constructor
    · intro hy
      obtain ⟨r,rfl⟩ := ha.surjective y
      have hr : ρ r = 0 := hc.injective ((hβ r).symm.trans (hy.trans hc0.symm))
      let d := I.sectionMk r ((hker r).mp hr)
      exact ⟨b d,(hμ d).trans (congrArg a (I.sheafι_app_sectionMk r ((hker r).mp hr)))⟩
    · rintro ⟨z,rfl⟩
      obtain ⟨d,rfl⟩ := hb.surjective z
      have hd : ρ (j d) = 0 := (hker (j d)).mpr (I.sheafι_app_mem V d)
      exact (congrArg β (hμ d)).trans ((hβ (j d)).trans ((congrArg c hd).trans hc0))

end
end BiranII.NativeClosedIdealLineAffineExact
