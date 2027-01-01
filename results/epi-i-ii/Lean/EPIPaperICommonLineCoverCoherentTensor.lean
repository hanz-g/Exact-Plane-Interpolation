import EPIPaperICommonLineCoverPointShift

/-! I, §§7–8. Twist the inclusion into the direct image by an invertible sheaf. The resulting comparison stays monic. The twisted coarse sheaf remains coherent and regular along the parameter. -/

namespace EPI.FastChain.LineCover
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
open TauCeti TauCeti.AlgebraicGeometry EPI.NativeSymmetricLineSheaf
open EPI.Incidence.Coble.TwoWeights.BinaryFrame.Presented
open scoped AlgebraicGeometry TensorProduct
universe u
variable {X Y : Scheme.{u}} {U : X.Opens} {O : Y.Opens} {F T : X.Modules} {M : Y.Modules}
    {ι : Type} {K : Type u} [Field K] {ν : Y ⟶ X} {ρ : F ⟶ (pushforward ν).obj M}
attribute [local instance] openAlgebra

section
/-! I, §§7–8. The twisted map into the direct image via adjunction, evaluated on an arbitrary pure tensor over an arbitrary open. -/
theorem adjoint_app (j : (pullback ν).obj F ⟶ M) (U : X.Opens) (s : Γ(F,U)) :
    onImage ((pullbackPushforwardAdjunction ν).homEquiv F M j) U s =
      j.app (ν ⁻¹ᵁ U) (ν.pullbackSections F U s) := rfl

theorem coadjoint_app (ρ : F ⟶ (pushforward ν).obj M) (U : X.Opens) (s : Γ(F,U)) :
    (((pullbackPushforwardAdjunction ν).homEquiv F M).symm ρ).app (ν ⁻¹ᵁ U)
      (ν.pullbackSections F U s) = onImage ρ U s := by
  rw [← adjoint_app,Equiv.apply_symm_apply]

def tensorImage (ρ : F ⟶ (pushforward ν).obj M) (T : X.Modules) :
    F ⊗ T ⟶ (pushforward ν).obj (M ⊗ (pullback ν).obj T) :=
  (pullbackPushforwardAdjunction ν).homEquiv _ _
    (CategoryTheory.Functor.OplaxMonoidal.δ (pullback ν) F T ≫
      ((pullbackPushforwardAdjunction ν).homEquiv F M).symm ρ ▷ (pullback ν).obj T)

theorem pull_tensor (ν : Y ⟶ X) (F : X.Modules) (l : Γ(T,U)) (s : Γ(F,U)) :
    (CategoryTheory.Functor.OplaxMonoidal.δ (pullback ν) F T).app (ν ⁻¹ᵁ U)
        (ν.pullbackSections (F ⊗ T) U (tmulRight F l s)) =
      tmulRight ((pullback ν).obj F) (ν.pullbackSections T U l) (ν.pullbackSections F U s) :=
  ν.δ_app_pullbackSections_μ F U T s l

theorem tensorImage_apply (ρ : F ⟶ (pushforward ν).obj M) (l : Γ(T,U)) (s : Γ(F,U)) :
    onImage (tensorImage ρ T) U (tmulRight F l s) =
      tmulRight M (ν.pullbackSections T U l) (onImage ρ U s) := by
  rw [tensorImage,adjoint_app]
  change (((pullbackPushforwardAdjunction ν).homEquiv F M).symm ρ ▷ (pullback ν).obj T).app
    (ν ⁻¹ᵁ U) ((CategoryTheory.Functor.OplaxMonoidal.δ (pullback ν) F T).app (ν ⁻¹ᵁ U)
        (ν.pullbackSections (F ⊗ T) U (tmulRight F l s))) = _
  rw [pull_tensor,whiskerRight_app_tmulRight,coadjoint_app]
end

section
/-! Tensoring the comparison with any invertible sheaf preserves the inclusion into the direct image. The source itself may be nonfree. -/
variable {G : X.Modules}

theorem mono_from_frames (S : InvertibleSheaf X) (j : F ⟶ G)
    (h : ∀ (B : X.Opens), IsAffineOpen B → LineFrame S.obj B → Function.Injective (j.app B)) :
    Mono j := by
  constructor
  intro N a b e
  apply Scheme.Modules.hom_ext
  intro U
  apply ConcreteCategory.hom_ext
  intro s
  apply TopCat.Presheaf.IsSheaf.section_ext F.isSheaf
  intro x hx
  obtain ⟨B,f,y,k,⟨l⟩⟩ := line_affine S hx
  refine ⟨B,k,y,?_⟩
  apply h B f l
  exact (j.naturality_apply (homOfLE k) _).trans
    ((congrArg (G.presheaf.map (homOfLE k).op) (congrArg (fun t : N ⟶ G => t.app U s) e)).trans
      (j.naturality_apply (homOfLE k) _).symm)

theorem tensorImage_injective [Mono ρ] (l : LineFrame T U) :
    Function.Injective ((tensorImage ρ T).app U) := by
  intro a b e
  obtain ⟨x,rfl⟩ := (twistFrame F l).surjective a
  obtain ⟨y,rfl⟩ := (twistFrame F l).surjective b
  change onImage (tensorImage ρ T) U (tmulRight F l.section₀ x) =
    onImage (tensorImage ρ T) U (tmulRight F l.section₀ y) at e
  rw [tensorImage_apply,tensorImage_apply] at e
  have k := (twistFrame M (l.onPreimage ν)).injective e
  exact congrArg (twistFrame F l) (onImage_injective (ρ:=ρ) U k)

theorem tensorImage_mono (ρ : F ⟶ (pushforward ν).obj M) [Mono ρ] (L : InvertibleSheaf X) :
    Mono (tensorImage ρ L.obj) :=
  mono_from_frames L _ fun _ _ l => tensorImage_injective l
end

section
/-! Any invertible twist preserves parameter regularity of the coarse sheaf. -/
open EPI.ActualPrincipalSpecialization

def tensorSections (F : X.Modules) (e : LineFrame T U) :
    (sectionsFunctor U).obj F ≃ₗ[Γ(X,U)] (sectionsFunctor U).obj (F ⊗ T) :=
  twistFrame F e

theorem tensorSections_apply (e : LineFrame T U) (x : Γ(F,U)) :
    tensorSections F e x = tmulRight F e.section₀ x := rfl

theorem twist_regular (L : InvertibleSheaf X) (τ : Γ(X,⊤)) [Mono (F.globalSectionsSmul τ)] :
    Mono ((F ⊗ L.obj).globalSectionsSmul τ) := by
  apply mono_from_frames L
  intro U _ l x y h
  obtain ⟨x,rfl⟩ := (tensorSections F l).surjective x
  obtain ⟨y,rfl⟩ := (tensorSections F l).surjective y
  erw [native_scalar_app_eq_smul,native_scalar_app_eq_smul] at h
  erw [← LinearEquiv.map_smul,← LinearEquiv.map_smul] at h
  have e := (tensorSections F l).injective h
  have k : (F.globalSectionsSmul τ).app U x = (F.globalSectionsSmul τ).app U y := by
    erw [native_scalar_app_eq_smul,native_scalar_app_eq_smul]
    exact e
  have u := (ModuleCat.mono_iff_injective _).mp
    ((sectionsFunctor U).map_mono (F.globalSectionsSmul τ)) k
  exact congrArg (tensorSections F l) u

theorem twist_coherent (F : X.Modules) [F.IsFinitePresentation] (L : InvertibleSheaf X) :
    (F ⊗ L.obj).IsFinitePresentation := by infer_instance
end

end
end EPI.FastChain.LineCover
