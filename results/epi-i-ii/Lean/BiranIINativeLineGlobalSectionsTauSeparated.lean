import EPIActualNativeDenseFrame
import EPIActualNativeKrullFrame
import BiranIINativeClosedIdealLineAffineExact

/-! Genuine global sections of a cofinally framed native line on
an integral locally Noetherian scheme are separated for the actual
parameter passing through a closed point. This is only Krull in
one actual affine open and native dense restriction, not proper
cohomology or fictitious completion. -/
namespace BiranII.NativeLineGlobalSectionsTauSeparated
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame EPI.ActualOpenModuleFrame
open EPI.ActualNativeDenseFrame BiranII.NativeProjectionPureFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_line_global_sections_tau_separated
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    (M : X.Modules) (hM : HasNativeCofinalFrames M) (τ : Γ(X,⊤))
    (x : X) (hx : x ∉ X.basicOpen τ) (z : Γ(M,⊤)) :
    (∀ n : ℕ, ∃ y : Γ(M,⊤), τ^n • y = z) → z = 0 := by
  intro h
  obtain ⟨W,_,hxW,⟨eW⟩⟩ := hM ⊤ x (Opens.mem_top x)
  obtain ⟨U,hUa,hxU,hUW⟩ := exists_isAffineOpen_mem_and_subset hxW
  let e := restrictNativeFrame M (homOfLE hUW) eW
  let _ : Nonempty U := ⟨⟨x,hxU⟩⟩
  let _ : IsDomain Γ(X,U) := inferInstance
  let _ : IsNoetherianRing Γ(X,U) := IsLocallyNoetherian.component_noetherian ⟨U,hUa⟩
  let c : Γ(X,U) := X.presheaf.map U.leTop.op τ
  have hc : ¬ IsUnit c := by
    intro hu
    have hO : X.basicOpen c = U := X.basicOpen_of_isUnit hu
    have hp : x ∈ X.basicOpen c := hO.symm ▸ hxU
    have hR : X.basicOpen c = U ⊓ X.basicOpen τ := X.basicOpen_res τ U.leTop.op
    exact hx ((hR.le hp).2)
  let J : Ideal Γ(X,U) := Ideal.span {c}
  have hJ : J ≠ ⊤ := fun he => hc (Ideal.span_singleton_eq_top.mp he)
  let s := ambientCompatibleFrameSection M U e
  have hb : Function.Bijective (fun r : Γ(X,U) => r • s) :=
    BiranII.NativeSubopenFrameIso.native_frame_top_bijective M U e
  let res := M.presheaf.map U.leTop.op
  obtain ⟨a,ha⟩ := hb.surjective (res z)
  have hPow (n : ℕ) : a ∈ J^n := by
    obtain ⟨y,hy⟩ := h n
    obtain ⟨q,hq⟩ := hb.surjective (res y)
    have hp : X.presheaf.map U.leTop.op (τ^n) = c^n :=
      map_pow (X.presheaf.map U.leTop.op).hom τ n
    have hy' : res z = c^n • res y := by
      exact (congrArg res.hom hy.symm).trans
        ((M.map_smul U.leTop (τ^n) y).trans
          (congrArg (fun r : Γ(X,U) => r • res y) hp))
    have he : a = c^n * q := hb.injective
      (ha.trans (hy'.trans ((congrArg (fun r : Γ(M,U) => c^n • r) hq.symm).trans
        (mul_smul (c^n) q s).symm)))
    have hm : a ∈ Ideal.span ({c^n} : Set Γ(X,U)) :=
      Ideal.mem_span_singleton.mpr ⟨q,he⟩
    exact (Ideal.span_singleton_pow c n).symm ▸ hm
  have hInf : (⨅ n : ℕ, J^n) = ⊥ := Ideal.iInf_pow_eq_bot_of_isDomain J hJ
  have hMem : a ∈ (⨅ n : ℕ, J^n) := Ideal.mem_iInf.mpr hPow
  have h0 : a = 0 := Ideal.mem_bot.mp (hInf ▸ hMem)
  have hz : res z = 0 :=
    ha.symm.trans ((congrArg (fun r : Γ(X,U) => r • s) h0).trans (zero_smul _ _))
  let P (D : X.Opens) : Prop := ∀ hD : D ≤ ⊤,
    Function.Injective (M.presheaf.map (homOfLE hD).op)
  have hP : P (⊤ ⊓ U) := fun _ =>
    restriction_injective_to_dense_open M hM U ⊤ ⟨x,hxU⟩
  have hInj := (show P U from (top_inf_eq U) ▸ hP) le_top
  apply hInj
  change res z = res 0
  exact hz.trans (map_zero res.hom).symm
end
end BiranII.NativeLineGlobalSectionsTauSeparated
