import BiranIINativeProjectionPureFrame
import BiranIINativeSubopenFrameIso
import BiranIINativeIdealLineMultiplication
import TauCeti.AlgebraicGeometry.IdealSheaf.Restriction
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

/-! The actual image of the weighted-line inclusion on any genuine
open chart is the extended ideal itself, not just a vector-space
rank. The pullback of the actual native multiplication is read
through ANY actual chart frame of the unweighted line. Changing
that frame multiplies by a unit, so the image ideal is unchanged.
This is the needed local target comparison before radial strict
jet readback; no concrete heavy original first Γ assertion is used. -/
namespace BiranII.NativeOpenWeightedLineInclusionImage
open AlgebraicGeometry CategoryTheory Scheme.Modules Scheme.IdealSheafData
open BiranII.NativeProjectionPureFrame BiranII.NativeSubopenFrameIso
open BiranII.NativeIdealLineMultiplication
open EPI.ActualSiteTensorSection EPI.ActualOpenModuleFrame EPI.ActualOpenDualFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

private theorem actual_frame_top_bijective
    {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N) :
    Function.Bijective (fun z : Γ(M,⊤) => e.hom.app ⊤ z) := by
  have hLeft : Function.LeftInverse
      (fun z : Γ(N,⊤) => e.inv.app ⊤ z)
      (fun z : Γ(M,⊤) => e.hom.app ⊤ z) := by
    intro z
    exact congrArg (fun q : M ⟶ M => q.app ⊤ z) e.hom_inv_id
  have hRight : Function.RightInverse
      (fun z : Γ(N,⊤) => e.inv.app ⊤ z)
      (fun z : Γ(M,⊤) => e.hom.app ⊤ z) := by
    intro z
    exact congrArg (fun q : N ⟶ N => q.app ⊤ z) e.inv_hom_id
  exact ⟨hLeft.injective,hRight.surjective⟩

theorem actual_native_open_weighted_line_inclusion_image
    {X Y : Scheme.{u}} (v : X ⟶ Y) [IsOpenImmersion v]
    (I : Y.IdealSheafData) (M : Y.Modules)
    (eM : (pullback v).obj M ≅ SheafOfModules.unit X.ringCatSheaf) :
    let U := v ''ᵁ (⊤ : X.Opens)
    ∀ _eU : SheafOfModules.unit U.toScheme.ringCatSheaf ≅ M.restrict U.ι,
      Set.range (fun z : Γ((pullback v).obj (siteTensor M I.sheaf),⊤) =>
        (show Γ(X,⊤) from
          eM.hom.app ⊤ (((pullback v).map (nativeIdealLineMultiplication I M)).app ⊤ z))) =
        ((I.comap v).sections (⊤ : X.Opens) : Set Γ(X,⊤)) := by
  intro U eU
  let L := siteTensor M I.sheaf
  let μ := nativeIdealLineMultiplication I M
  let η (N : Y.Modules) := (restrictFunctorIsoPullback v).app N
  let transfer (N : Y.Modules) (z : Γ(N,U)) : Γ((pullback v).obj N,⊤) :=
    (η N).hom.app ⊤ ((N.restrictAppIso v ⊤).inv z)
  have hTransfer (N : Y.Modules) : Function.Bijective (transfer N) :=
    (actual_frame_top_bijective (η N)).comp
      (ConcreteCategory.bijective_of_isIso (N.restrictAppIso v ⊤).inv)
  let C (z : Γ(M,U)) : Γ(X,⊤) := eM.hom.app ⊤ (transfer M z)
  have hC : Function.Bijective C :=
    (actual_frame_top_bijective eM).comp (hTransfer M)
  let ρ := (v.appIso (⊤ : X.Opens)).hom
  have hCmul (r : Γ(Y,U)) (z : Γ(M,U)) : C (r • z) = ρ r * C z := by
    have hRest := Scheme.Modules.smul_restrictAppIso_inv v M (⊤ : X.Opens) r
    have h₁ : (M.restrictAppIso v ⊤).inv (r • z) =
        ρ r • (M.restrictAppIso v ⊤).inv z :=
      congrArg (fun q : Γ(M,U) ⟶ Γ(M.restrict v,⊤) => q z) hRest
    have h₂ := ((η M).hom.val.app (Opposite.op (⊤ : X.Opens))).hom.map_smul
      (ρ r) ((M.restrictAppIso v ⊤).inv z)
    have h₃ := (eM.hom.val.app (Opposite.op (⊤ : X.Opens))).hom.map_smul
      (ρ r) (transfer M z)
    change eM.hom.app ⊤ ((η M).hom.app ⊤ ((M.restrictAppIso v ⊤).inv (r • z))) = _
    rw [h₁]
    change (η M).hom.app ⊤ (ρ r • (M.restrictAppIso v ⊤).inv z) =
      ρ r • transfer M z at h₂
    change eM.hom.app ⊤ (ρ r • transfer M z) = ρ r * C z at h₃
    rw [h₂]
    exact h₃
  have hNat (z : Γ(L,U)) :
      eM.hom.app ⊤ (((pullback v).map μ).app ⊤ (transfer L z)) =
        C (μ.app U z) := by
    have hn := (restrictFunctorIsoPullback v).hom.naturality μ
    have h := congrArg
      (fun q : L.restrict v ⟶ (pullback v).obj M =>
        q.app ⊤ ((L.restrictAppIso v ⊤).inv z)) hn
    change transfer M (μ.app U z) = ((pullback v).map μ).app ⊤ (transfer L z) at h
    exact congrArg (eM.hom.app ⊤).hom h.symm
  let t := ambientCompatibleFrameSection M U eU
  have hBasis : Function.Bijective (fun r : Γ(Y,U) => r • t) :=
    native_frame_top_bijective M U eU
  obtain ⟨a,ha⟩ := (hC.comp hBasis).surjective 1
  have hUnit : IsUnit (C t) :=
    IsUnit.of_mul_eq_one_right (ρ a) ((hCmul a t).symm.trans ha)
  let u := hUnit.unit
  have hu : (u : Γ(X,⊤)) = C t := IsUnit.unit_spec hUnit
  have hPure : Function.Bijective (fun s : Γ(I.sheaf,U) =>
      pureSection M I.sheaf U t s) :=
    actual_native_pure_frame_section_bijective U M I.sheaf eU
  have hCoeff (s : Γ(I.sheaf,U)) :
      C (μ.app U (pureSection M I.sheaf U t s)) = ρ (I.sheafι.app U s) * C t :=
    (congrArg C (actual_native_ideal_line_mul_pure I M U t s)).trans
      (hCmul (I.sheafι.app U s) t)
  apply Set.ext (α := Γ(X,⊤))
  intro r
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨y,rfl⟩ := (hTransfer L).surjective z
    obtain ⟨s,rfl⟩ := hPure.surjective y
    let p : Γ(X,⊤) := ρ (I.sheafι.app U s)
    have hp : p ∈ (I.comap v).sections ⊤ :=
      (I.appIso_hom_mem_sections_comap_iff v
        (I.sheafι.app U s)).mpr (I.sheafι_app_mem U s)
    have hprod : p * C t ∈ (I.comap v).sections ⊤ :=
      Ideal.mul_mem_right (C t) ((I.comap v).sections ⊤) hp
    have hval :
        (show Γ(X,⊤) from eM.hom.app ⊤ (((pullback v).map μ).app ⊤
          (transfer L (pureSection M I.sheaf U t s)))) = p * C t :=
      (hNat (pureSection M I.sheaf U t s)).trans (hCoeff s)
    change (show Γ(X,⊤) from eM.hom.app ⊤ (((pullback v).map μ).app ⊤
      (transfer L (pureSection M I.sheaf U t s)))) ∈ (I.comap v).sections ⊤
    rw [hval]
    exact hprod
  · intro hr
    let r₀ : Γ(X,⊤) := r
    have hr₀ : r₀ ∈ (I.comap v).sections ⊤ := hr
    let a' : Γ(X,⊤) := r₀ * (↑u⁻¹ : Γ(X,⊤))
    have ha' : a' ∈ (I.comap v).sections ⊤ :=
      Ideal.mul_mem_right (↑u⁻¹ : Γ(X,⊤)) ((I.comap v).sections ⊤) hr₀
    let s₀ := (v.appIso (⊤ : X.Opens)).inv a'
    have hs₀ : s₀ ∈ I.sections U := (I.mem_sections_comap_iff v ⊤ a').mp ha'
    let s : Γ(I.sheaf,U) := I.sectionMk s₀ hs₀
    refine ⟨transfer L (pureSection M I.sheaf U t s),?_⟩
    have hs : I.sheafι.app U s = s₀ := I.sheafι_app_sectionMk s₀ hs₀
    have hρ : ρ s₀ = a' := (v.appIso (⊤ : X.Opens)).inv_hom_id_apply a'
    let w : Γ(X,⊤) := eM.hom.app ⊤ (((pullback v).map μ).app ⊤
      (transfer L (pureSection M I.sheaf U t s)))
    change w = r₀
    have h₁ : w = ρ (I.sheafι.app U s) * C t :=
      (hNat (pureSection M I.sheaf U t s)).trans (hCoeff s)
    have h₂ : ρ (I.sheafι.app U s) * C t = a' * (u : Γ(X,⊤)) := by
      rw [hs,hρ,← hu]
    have h₃ : a' * (u : Γ(X,⊤)) = r₀ := by
      change (r₀ * (↑u⁻¹ : Γ(X,⊤))) * (u : Γ(X,⊤)) = r₀
      rw [mul_assoc,Units.inv_mul,mul_one]
    exact h₁.trans (h₂.trans h₃)

end
end BiranII.NativeOpenWeightedLineInclusionImage
