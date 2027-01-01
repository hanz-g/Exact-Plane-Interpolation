import EPIActualNativeModuleCommonImage
import EPIActualNativeFramedSectionRange
import EPIActualOpenNativeDualTensorEvaluation

/-! Compare two original native morphisms from their genuine smaller
open maps, using the actual section transport and original inclusions. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualModulePointwiseLift EPI.ActualNativeFramedRange
open scoped AlgebraicGeometry

namespace EPI.ActualNativeRestrictedImage
universe u
variable {X : Scheme.{u}} {A B C : X.Modules}

private abbrev O (Y : Scheme.{u}) : Y.Modules := SheafOfModules.unit Y.ringCatSheaf

private theorem ambient_read_restrict_app {D E : X.Modules} (m : D ⟶ E) (U : X.Opens)
    (t : Γ(D.restrict U.ι,⊤)) :
    nativeOpenTopLinearEquiv E U (((restrictFunctor U.ι).map m).app ⊤ t) =
      m.app U (nativeOpenTopLinearEquiv D U t) := by
  let W := U.ι ''ᵁ (⊤ : U.toScheme.Opens)
  let j : U ⟶ W := eqToHom U.ι_image_top.symm
  let s : Γ(D,W) := (D.restrictAppIso U.ι ⊤).hom t
  change E.presheaf.map j.op (m.app W s) = m.app U (D.presheaf.map j.op s)
  exact (ConcreteCategory.congr_hom (m.mapPresheaf.naturality j.op) s).symm

private theorem ambient_app_injective {D E : X.Modules} (m : D ⟶ E) (U : X.Opens)
    (h : Function.Injective (((restrictFunctor U.ι).map m).app ⊤)) :
    Function.Injective (m.app U) := by
  let d := nativeOpenTopLinearEquiv D U
  let e := nativeOpenTopLinearEquiv E U
  intro s t he
  obtain ⟨s',rfl⟩ := d.surjective s
  obtain ⟨t',rfl⟩ := d.surjective t
  exact congrArg d (h (e.injective ((ambient_read_restrict_app m U s').trans
    (he.trans (ambient_read_restrict_app m U t').symm))))

private theorem ambient_app_range_eq (f : A ⟶ C) (g : B ⟶ C) (U : X.Opens)
    (h : Set.range (((restrictFunctor U.ι).map f).app ⊤) =
      Set.range (((restrictFunctor U.ι).map g).app ⊤)) :
    Set.range (f.app U) = Set.range (g.app U) := by
  have hRead {D : X.Modules} (m : D ⟶ C) :
      Set.range (m.app U) = (fun r : Γ(C.restrict U.ι,⊤) => nativeOpenTopLinearEquiv C U r) ''
        Set.range (((restrictFunctor U.ι).map m).app ⊤) := by
    ext z
    constructor
    · rintro ⟨a,rfl⟩
      obtain ⟨b,rfl⟩ := (nativeOpenTopLinearEquiv D U).surjective a
      exact ⟨_,⟨b,rfl⟩,ambient_read_restrict_app m U b⟩
    · rintro ⟨_,⟨b,rfl⟩,rfl⟩
      exact ⟨nativeOpenTopLinearEquiv D U b,(ambient_read_restrict_app m U b).symm⟩
  rw [hRead f,hRead g,h]

/-- On cofinal actual opens, framed inclusion maps into the same
native ambient module have the same range if their chart ring
coefficients generate the same ideals and both are regular. -/
theorem native_iso_of_cofinal_framed_principal_images (f : A ⟶ C) (g : B ⟶ C)
    (h : ∀ (U : X.Opens) (x : U), ∃ (V : X.Opens) (_ : V ⟶ U), x.val ∈ V ∧
      ∃ (eA : O V.toScheme ≅ A.restrict V.ι) (eB : O V.toScheme ≅ B.restrict V.ι)
        (eC : O V.toScheme ≅ C.restrict V.ι) (a b : Γ(V.toScheme,⊤)),
        IsRegular a ∧ IsRegular b ∧
        eA.hom ≫ (restrictFunctor V.ι).map f = (O V.toScheme).globalSectionsSmul a ≫ eC.hom ∧
        eB.hom ≫ (restrictFunctor V.ι).map g = (O V.toScheme).globalSectionsSmul b ≫ eC.hom ∧
        Ideal.span ({a} : Set Γ(V.toScheme,⊤)) = Ideal.span ({b} : Set Γ(V.toScheme,⊤))) :
    ∃ e : A ≅ B, e.hom ≫ g = f := by
  have hLoc (U : X.Opens) (x : U) :
      ∃ (V : X.Opens) (_ : V ⟶ U), x.val ∈ V ∧
        Function.Injective (f.app V) ∧ Function.Injective (g.app V) ∧
        Set.range (f.app V) = Set.range (g.app V) := by
    obtain ⟨V,j,hx,eA,eB,eC,a,b,ha,hb,hfa,hgb,he⟩ := h U x
    let u := (restrictFunctor V.ι).map f
    let v := (restrictFunctor V.ι).map g
    exact ⟨V,j,hx,ambient_app_injective f V (native_framed_app_injective u eA eC a hfa ha),
      ambient_app_injective g V (native_framed_app_injective v eB eC b hgb hb),
      ambient_app_range_eq f g V (native_framed_app_range_congr u v eA eB eC a b hfa hgb he)⟩
  have hf (U : X.Opens) : Function.Injective (f.app U) :=
    native_app_injective_of_locally_injective f (fun U x => by
      obtain ⟨V,j,hx,he,_,_⟩ := hLoc U x
      exact ⟨V,j,hx,he⟩) U
  have hg (U : X.Opens) : Function.Injective (g.app U) :=
    native_app_injective_of_locally_injective g (fun U x => by
      obtain ⟨V,j,hx,_,he,_⟩ := hLoc U x
      exact ⟨V,j,hx,he⟩) U
  refine native_iso_of_mutual_local_image f g hf hg ?_ ?_
  · intro U s x
    obtain ⟨V,j,hx,_,_,he⟩ := hLoc U x
    let s' : Γ(A,V) := A.presheaf.map j.op s
    have hs : f.app V s' ∈ Set.range (g.app V) :=
      (congrArg (fun S : Set Γ(C,V) => f.app V s' ∈ S) he).mp ⟨s',rfl⟩
    obtain ⟨t,ht⟩ := hs
    exact ⟨V,j,hx,t,ht.trans (ConcreteCategory.congr_hom (f.mapPresheaf.naturality j.op) s)⟩
  · intro U s x
    obtain ⟨V,j,hx,_,_,he⟩ := hLoc U x
    let s' : Γ(B,V) := B.presheaf.map j.op s
    have hs : g.app V s' ∈ Set.range (f.app V) :=
      (congrArg (fun S : Set Γ(C,V) => g.app V s' ∈ S) he.symm).mp ⟨s',rfl⟩
    obtain ⟨t,ht⟩ := hs
    exact ⟨V,j,hx,t,ht.trans (ConcreteCategory.congr_hom (g.mapPresheaf.naturality j.op) s)⟩

end EPI.ActualNativeRestrictedImage
