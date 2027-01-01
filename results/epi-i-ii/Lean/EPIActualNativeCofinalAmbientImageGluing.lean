import EPIActualNativeCommonImageOpenRestriction

/-! Glue a comparison on an actual open from native equality of images
on cofinal ambient opens. One need not re-identify the restricted
ideal's affine coefficients or assume a second chart model. -/
noncomputable section
namespace EPI.ActualNativeCommonImageOpenRestriction
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open Scheme.Modules EPI.ActualModulePointwiseLift
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

theorem native_iso_on_open_of_cofinal_ambient_common_images
    {Y : Scheme.{u}} (U : Y.Opens) {A B M : Y.Modules} (F : A ⟶ M) (G : B ⟶ M)
    (h : ∀ (W : Y.Opens) (_ : W ≤ U) (x : W),
      ∃ (V : Y.Opens) (_ : V ≤ W), x.val ∈ V ∧
        Function.Injective (F.app V) ∧ Function.Injective (G.app V) ∧
        Set.range (F.app V) = Set.range (G.app V)) :
    ∃ e : A.restrict U.ι ≅ B.restrict U.ι,
      e.hom ≫ (restrictFunctor U.ι).map G = (restrictFunctor U.ι).map F := by
  let j := U.ι
  let f := (restrictFunctor j).map F
  let g := (restrictFunctor j).map G
  have H (W : U.toScheme.Opens) (x : W) :
      ∃ (V : U.toScheme.Opens) (_ : V ⟶ W), x.val ∈ V ∧
        Function.Injective (f.app V) ∧ Function.Injective (g.app V) ∧
        Set.range (f.app V) = Set.range (g.app V) := by
    let B₀ := j ''ᵁ W
    have hB : B₀ ≤ U := U.ι_image_le W
    let x₀ : B₀ := ⟨j x.val,⟨x.val,x.property,rfl⟩⟩
    obtain ⟨D,hD,hx,hF,hG,hI⟩ := h B₀ hB x₀
    let V₀ := j ⁻¹ᵁ D
    have hVD : V₀ ≤ W :=
      (j.preimage_mono hD).trans_eq (j.preimage_image_eq W)
    have him : j ''ᵁ V₀ = D :=
      (j.image_preimage_eq_opensRange_inf D).trans
        ((congrArg (fun O : Y.Opens => O ⊓ D) U.opensRange_ι).trans
          (inf_eq_right.mpr (hD.trans hB)))
    have hOn : Function.Injective (F.app (j ''ᵁ V₀)) ∧ Function.Injective (G.app (j ''ᵁ V₀)) ∧
        Set.range (F.app (j ''ᵁ V₀)) = Set.range (G.app (j ''ᵁ V₀)) :=
      (congrArg (fun Q : Y.Opens => Function.Injective (F.app Q) ∧ Function.Injective (G.app Q) ∧
        Set.range (F.app Q) = Set.range (G.app Q)) him).mpr ⟨hF,hG,hI⟩
    exact ⟨V₀,homOfLE hVD,hx,actual_native_restriction_preserves_local_common_image
      j F G V₀ hOn.1 hOn.2.1 hOn.2.2⟩
  have hF (W : U.toScheme.Opens) : Function.Injective (f.app W) :=
    native_app_injective_of_locally_injective f (fun W x => by
      obtain ⟨V,i,hx,hi,_,_⟩ := H W x
      exact ⟨V,i,hx,hi⟩) W
  have hG (W : U.toScheme.Opens) : Function.Injective (g.app W) :=
    native_app_injective_of_locally_injective g (fun W x => by
      obtain ⟨V,i,hx,_,hi,_⟩ := H W x
      exact ⟨V,i,hx,hi⟩) W
  change ∃ e : A.restrict j ≅ B.restrict j, e.hom ≫ g = f
  refine native_iso_of_mutual_local_image f g hF hG ?_ ?_
  · intro W s x
    obtain ⟨V,i,hx,_,_,hI⟩ := H W x
    let t : Γ(A.restrict j,V) := (A.restrict j).presheaf.map i.op s
    have hs : f.app V t ∈ Set.range (g.app V) :=
      (congrArg (fun R : Set Γ(M.restrict j,V) => f.app V t ∈ R) hI).mp ⟨t,rfl⟩
    obtain ⟨w,hw⟩ := hs
    exact ⟨V,i,hx,w,hw.trans (ConcreteCategory.congr_hom (f.mapPresheaf.naturality i.op) s)⟩
  · intro W s x
    obtain ⟨V,i,hx,_,_,hI⟩ := H W x
    let t : Γ(B.restrict j,V) := (B.restrict j).presheaf.map i.op s
    have hs : g.app V t ∈ Set.range (f.app V) :=
      (congrArg (fun R : Set Γ(M.restrict j,V) => g.app V t ∈ R) hI.symm).mp ⟨t,rfl⟩
    obtain ⟨w,hw⟩ := hs
    exact ⟨V,i,hx,w,hw.trans (ConcreteCategory.congr_hom (g.mapPresheaf.naturality i.op) s)⟩

end EPI.ActualNativeCommonImageOpenRestriction
