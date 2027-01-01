import BiranIINativeSiteTensorSwapLastFrames

namespace BiranII.NativeSiteTensorSwapLastCover
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenModuleFrame EPI.SchemeNativeCoverFrameCocycle
open BiranII.NativeSiteTensorSwapLastFrames
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
variable {X : Scheme.{u}} (A B C : X.Modules)
variable {ι : Type u} (V : ι → X.Opens)
variable (e : ∀ i, O (V i).toScheme ≅ A.restrict (V i).ι)
  (f : ∀ i, O (V i).toScheme ≅ B.restrict (V i).ι)
  (g : ∀ i, O (V i).toScheme ≅ C.restrict (V i).ι)

def startFrames : NativeCoverFrames V (siteTensor (siteTensor A B) C) where
  frame i := ambientCompatibleFrameSection _ (V i) (startFrame A B C (e i) (f i) (g i))
  basis i W hW := ambientCompatibleFrameSection_bijective _ (V i)
    (startFrame A B C (e i) (f i) (g i)) W hW

def swapFrames : NativeCoverFrames V (siteTensor (siteTensor A C) B) where
  frame i := ambientCompatibleFrameSection _ (V i) (swapFrame A B C (e i) (f i) (g i))
  basis i W hW := ambientCompatibleFrameSection_bijective _ (V i)
    (swapFrame A B C (e i) (f i) (g i)) W hW

theorem actual_native_site_tensor_swap_last_same_transitions :
    SameNativeFrameTransitions (startFrames A B C V e f g) (swapFrames A B C V e f g) := by
  intro i j
  let H := V i ⊓ V j
  let h₀ : H ≤ V i := inf_le_left
  let h₁ : H ≤ V j := inf_le_right
  let a₀ := A.presheaf.map (homOfLE h₀).op (ambientCompatibleFrameSection A (V i) (e i))
  let a₁ := A.presheaf.map (homOfLE h₁).op (ambientCompatibleFrameSection A (V j) (e j))
  let b₀ := B.presheaf.map (homOfLE h₀).op (ambientCompatibleFrameSection B (V i) (f i))
  let b₁ := B.presheaf.map (homOfLE h₁).op (ambientCompatibleFrameSection B (V j) (f j))
  let c₀ := C.presheaf.map (homOfLE h₀).op (ambientCompatibleFrameSection C (V i) (g i))
  let c₁ := C.presheaf.map (homOfLE h₁).op (ambientCompatibleFrameSection C (V j) (g j))
  obtain ⟨r,hr⟩ := (ambientCompatibleFrameSection_bijective A (V i) (e i) H h₀).surjective a₁
  obtain ⟨s,hs⟩ := (ambientCompatibleFrameSection_bijective B (V i) (f i) H h₀).surjective b₁
  obtain ⟨t,ht⟩ := (ambientCompatibleFrameSection_bijective C (V i) (g i) H h₀).surjective c₁
  change r • a₀ = a₁ at hr
  change s • b₀ = b₁ at hs
  change t • c₀ = c₁ at ht
  have hL : pureSection (siteTensor A B) C H (pureSection A B H a₁ b₁) c₁ =
      ((r*s)*t) • pureSection (siteTensor A B) C H (pureSection A B H a₀ b₀) c₀ := by
    rw [← hr,← hs,← ht,pureSection_smul_smul,pureSection_smul_smul]
  have hR : pureSection (siteTensor A C) B H (pureSection A C H a₁ c₁) b₁ =
      ((r*s)*t) • pureSection (siteTensor A C) B H (pureSection A C H a₀ c₀) b₀ := by
    rw [← hr,← hs,← ht,pureSection_smul_smul,pureSection_smul_smul]
    exact congrArg (fun q => q • pureSection (siteTensor A C) B H (pureSection A C H a₀ c₀) b₀) (by ac_rfl)
  refine ⟨(r*s)*t,?_,?_⟩
  · exact (actual_restricted_start_frame_value A B C (e j) (f j) (g j) h₁).trans
      (hL.trans (congrArg (((r*s)*t) • ·)
        (actual_restricted_start_frame_value A B C (e i) (f i) (g i) h₀).symm))
  · exact (actual_restricted_swap_frame_value A B C (e j) (f j) (g j) h₁).trans
      (hR.trans (congrArg (((r*s)*t) • ·)
        (actual_restricted_swap_frame_value A B C (e i) (f i) (g i) h₀).symm))

def actualNativeSiteTensorSwapLastCoverIso (hCover : (⨆ i, V i) = ⊤) :
    siteTensor (siteTensor A B) C ≅ siteTensor (siteTensor A C) B :=
  globalFrameIso (startFrames A B C V e f g) (swapFrames A B C V e f g)
    hCover (actual_native_site_tensor_swap_last_same_transitions A B C V e f g)

theorem actual_native_site_tensor_swap_last_cover_value (hCover : (⨆ i,V i) = ⊤)
    (i : ι) (W : X.Opens) (hW : W ≤ V i) (r : Γ(X,W)) :
    (actualNativeSiteTensorSwapLastCoverIso A B C V e f g hCover).hom.app W
      (r • (siteTensor (siteTensor A B) C).presheaf.map (homOfLE hW).op
        (ambientCompatibleFrameSection _ (V i) (startFrame A B C (e i) (f i) (g i)))) =
      r • (siteTensor (siteTensor A C) B).presheaf.map (homOfLE hW).op
        (ambientCompatibleFrameSection _ (V i) (swapFrame A B C (e i) (f i) (g i))) :=
  globalFrameIso_on_chart (startFrames A B C V e f g) (swapFrames A B C V e f g)
    hCover (actual_native_site_tensor_swap_last_same_transitions A B C V e f g) i W hW r
end
end BiranII.NativeSiteTensorSwapLastCover
