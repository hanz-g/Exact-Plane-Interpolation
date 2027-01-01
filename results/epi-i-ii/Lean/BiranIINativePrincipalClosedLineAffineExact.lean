import BiranIINativeClosedIdealLineAffineExact
import EPIActualPrincipalScalarGluing

/-! True multiplication by the actual global parameter, not a
replacement ideal-tensor map. Exactness on the literal affine frame
uses its regular coefficient and the genuine closed adjunction unit. -/
namespace BiranII.NativePrincipalClosedLineAffineExact
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenModuleFrame EPI.ActualPrincipalSpecialization
open EPI.ActualNativePullbackSections EPI.ActualPullbackOpenFrame
open EPI.ActualNativePulledFrameUnit
open BiranII.NativeProjectionPureFrame BiranII.NativeClosedLineDiagram
open BiranII.NativeClosedIdealLineAffineExact
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_principal_closed_line_affine_exact
    {X : Scheme.{u}} (I : X.IdealSheafData) (M : X.Modules) (τ : Γ(X,⊤))
    (U : X.affineOpens)
    (e : SheafOfModules.unit U.val.toScheme.ringCatSheaf ≅ M.restrict U.val.ι)
    (hI : I.ideal U = Ideal.span {(X.presheaf.map U.val.leTop.op τ)})
    (hReg : Function.Injective (fun r : Γ(X,U.val) =>
      (X.presheaf.map U.val.leTop.op τ) * r)) :
    Function.Injective ((M.globalSectionsSmul τ).app U.val) ∧
    Function.Surjective ((nativePushPullLineUnit I.subschemeι M).app U.val) ∧
    Function.Exact ((M.globalSectionsSmul τ).app U.val)
      ((nativePushPullLineUnit I.subschemeι M).app U.val) := by
  let V := U.val
  let f := I.subschemeι
  let W := f ⁻¹ᵁ V
  let P := (pullback f).obj M
  let t : Γ(X,V) := X.presheaf.map V.leTop.op τ
  let s := ambientCompatibleFrameSection M V e
  let z := actualNativePullSection f M V s
  let μ := (M.globalSectionsSmul τ).app V
  let β := (nativePushPullLineUnit f M).app V
  let a : Γ(X,V) → Γ(M,V) := fun r => r • s
  let c : Γ(I.subscheme,W) → Γ(P,W) := fun r => r • z
  let ρ : Γ(X,V) →+* Γ(I.subscheme,W) := (f.app V).hom
  have ha : Function.Bijective a := BiranII.NativeSubopenFrameIso.native_frame_top_bijective M V e
  have hc : Function.Bijective c := by
    have h := BiranII.NativeSubopenFrameIso.native_frame_top_bijective P W (pullbackOpenFrame f V M e)
    rw [actual_pullback_open_frame_ambient_section f V M e] at h
    exact h
  have hμ (r : Γ(X,V)) : μ (a r) = a (t*r) := by
    exact (native_scalar_app_eq_smul M τ V (a r)).trans (mul_smul t r s).symm
  have hβ (r : Γ(X,V)) : β (a r) = c (ρ r) :=
    actualNativePullSection_mul f M V r s
  have hc0 : c 0 = 0 := zero_smul _ _
  have hker (r : Γ(X,V)) : ρ r = 0 ↔ r ∈ Ideal.span ({t} : Set Γ(X,V)) := by
    change r ∈ RingHom.ker (f.app V).hom ↔ _
    rw [I.ker_subschemeι_app U,hI]
  refine ⟨?_, (actual_native_closed_ideal_line_affine_exact I M U e).2.1, ?_⟩
  · intro x y hxy
    obtain ⟨p,rfl⟩ := ha.surjective x
    obtain ⟨q,rfl⟩ := ha.surjective y
    apply congrArg a
    apply hReg
    apply ha.injective
    exact (hμ p).symm.trans (hxy.trans (hμ q))
  · intro y
    constructor
    · intro hy
      obtain ⟨r,rfl⟩ := ha.surjective y
      have hr : ρ r = 0 := hc.injective ((hβ r).symm.trans (hy.trans hc0.symm))
      obtain ⟨q,hq⟩ := Ideal.mem_span_singleton.mp ((hker r).mp hr)
      exact ⟨a q,(hμ q).trans (congrArg a hq.symm)⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨q,rfl⟩ := ha.surjective x
      have hq : ρ (t*q) = 0 := (hker (t*q)).mpr
        (Ideal.mem_span_singleton.mpr ⟨q,rfl⟩)
      exact (congrArg β (hμ q)).trans ((hβ (t*q)).trans ((congrArg c hq).trans hc0))
end
end BiranII.NativePrincipalClosedLineAffineExact
