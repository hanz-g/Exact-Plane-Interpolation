import EPIActualNativeRestrictedImage
import EPIActualNativeFrameCoefficient
import EPIActualSmallerOpenPullbackFrame
import EPIActualRegularPrincipalPullbackAffine

/-! On regular principal charts, the native pullback of an included
ideal sheaf equals the actual image ideal sheaf when this image is
again regularly principal. No pullback-flatness premise is used. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualIdealRegularFrame EPI.ActualOpenModuleFrame EPI.ActualOpenDualFrame
open EPI.ActualNativeFrameCoefficient EPI.ActualNativeRestrictedImage
open EPI.ActualPullbackOpenFrame EPI.ActualSmallerOpenPullbackFrame EPI.ActualRegularPrincipalPullback
open scoped AlgebraicGeometry

namespace EPI.ActualNativeRegularIdealPullback
universe u
variable {X Y : Scheme.{u}}

private abbrev O (T : Scheme.{u}) : T.Modules := SheafOfModules.unit T.ringCatSheaf

private def frameUnit (U : Y.Opens) : O U.toScheme ≅ (O Y).restrict U.ι := by
  refine frameIso (O Y) U (1 : Γ(Y,U)) ?_
  intro V hV
  change Function.Bijective (fun r : Γ(Y,V) => r * Y.presheaf.map (homOfLE hV).op (1 : Γ(Y,U)))
  simp only [map_one,mul_one]
  exact ⟨fun _ _ h => h, fun a => ⟨a,rfl⟩⟩

private def affineIdealFrame (I : Y.IdealSheafData) (U : Y.affineOpens)
    (a : Γ(Y,U.val)) (ha : IsRegular a) (hI : I.ideal U = Ideal.span (Set.singleton a)) :
    O U.val.toScheme ≅ I.sheaf.restrict U.val.ι :=
  frameIso I.sheaf U.val (generatorSection I U a hI)
    (scalar_mul_generator_bijective_on_subopen I U a hI ha.left)

private theorem affineIdealFrame_coeff (I : Y.IdealSheafData) (U : Y.affineOpens)
    (a : Γ(Y,U.val)) (ha : IsRegular a) (hI : I.ideal U = Ideal.span (Set.singleton a)) :
    (affineIdealFrame I U a ha hI).hom ≫ (restrictFunctor U.val.ι).map I.sheafι =
      (O U.val.toScheme).globalSectionsSmul (U.val.topIso.inv a) ≫ (frameUnit U.val).hom := by
  let s := generatorSection I U a hI
  have hs : Scheme.Modules.Hom.app (X := Y) I.sheafι U.val s = a :=
    I.sheafι_app_sectionMk _ _
  have h := frameHom_comp_native_restrict_map I.sheafι U.val s
  change _ = _ ≫ frameHom (O Y) U.val (1 : Γ(Y,U.val))
  exact h.trans ((congrArg (frameHom (O Y) U.val) hs).trans
    ((congrArg (frameHom (O Y) U.val) (mul_one a).symm).trans
      (frameHom_scalar_coefficient (O Y) U.val (1 : Γ(Y,U.val)) a)))

private theorem ambient_unit_frame_section_isUnit (V : X.Opens)
    (e : O V.toScheme ≅ (O X).restrict V.ι) :
    IsUnit (show Γ(X,V) from ambientCompatibleFrameSection (O X) V e) := by
  let b : Γ(X,V) := ambientCompatibleFrameSection (O X) V e
  have hh := ambientCompatibleFrameSection_bijective (O X) V e V le_rfl
  have hId : (homOfLE (le_rfl : V ≤ V)).op = 𝟙 (op V) := Subsingleton.elim _ _
  have hb : (O X).presheaf.map (homOfLE (le_rfl : V ≤ V)).op b = b :=
    (congrArg (fun j : op V ⟶ op V => (O X).presheaf.map j b) hId).trans
      (ConcreteCategory.congr_hom ((O X).presheaf.map_id (op V)) b)
  rw [hb] at hh
  obtain ⟨r,hr⟩ := hh.2 (1 : Γ(X,V))
  change r*b = 1 at hr
  exact ⟨⟨b,r,(mul_comm b r).trans hr,hr⟩,rfl⟩

abbrev nativePulledIncludedIdeal (f : X ⟶ Y) (I : Y.IdealSheafData) :
    (pullback f).obj I.sheaf ⟶ O X :=
  (pullback f).map I.sheafι ≫ (pullbackUnitIso f).hom

/-- Coherent native pullback of the genuine ideal module into the same
actual structure sheaf. Locally one compares the very same coefficient
on the same actual affine open, not an alternative ideal module. -/
theorem exists_native_pullback_regular_ideal_iso (f : X ⟶ Y) (I : Y.IdealSheafData)
    (hChart : ∀ (T : X.Opens) (x : T),
      ∃ (U : Y.affineOpens) (V : X.affineOpens) (_ : V.val ≤ T),
        x.val ∈ V.val ∧ V.val ≤ f ⁻¹ᵁ U.val ∧
        ∃ (a : Γ(Y,U.val)) (b : Γ(X,V.val)),
          IsRegular a ∧ I.ideal U = Ideal.span (Set.singleton a) ∧
          IsRegular b ∧ b ∈ (I.comap f).ideal V) :
    ∃ e : (pullback f).obj I.sheaf ≅ (I.comap f).sheaf,
      e.hom ≫ (I.comap f).sheafι = nativePulledIncludedIdeal f I := by
  let D := I.comap f
  refine native_iso_of_cofinal_framed_principal_images (nativePulledIncludedIdeal f I) D.sheafι ?_
  intro T x
  obtain ⟨U,V,hVT,hV,hVU,a,b,ha,hI,hb,hbI⟩ := hChart T x
  let aV : Γ(X,V.val) := f.appLE U.val V.val hVU a
  have hD : D.ideal V = Ideal.span (Set.singleton aV) :=
    actual_principal_ideal_comap_on_smaller_affine f I U V hVU a hI
  have hbV : b ∈ Ideal.span (Set.singleton aV) :=
    (congrArg (fun J : Ideal Γ(X,V.val) => b ∈ J) hD).mp hbI
  have haV : IsRegular aV := regular_of_regular_mem_principal hb hbV
  let eJ := affineIdealFrame I U a ha hI
  let eO := actualSmallerOpenPullbackFrame f U.val V.val hVU (O Y) (frameUnit U.val)
  let eA := actualSmallerOpenPullbackFrame f U.val V.val hVU I.sheaf eJ
  let eC := eO ≪≫ (restrictFunctor V.val.ι).mapIso (pullbackUnitIso f)
  let u : Γ(X,V.val) := ambientCompatibleFrameSection (O X) V.val eC
  have hu : IsUnit u := ambient_unit_frame_section_isUnit V.val eC
  let c := aV*u
  have hD' : D.ideal V = Ideal.span (Set.singleton c) :=
    hD.trans (show Ideal.span (Set.singleton (aV*u)) = Ideal.span (Set.singleton aV) from
      Ideal.span_singleton_mul_right_unit hu aV).symm
  let s := generatorSection D V c hD'
  let eB := affineIdealFrame D V c (haV.mul hu.isRegular) hD'
  have hDread : Scheme.Modules.Hom.app (X := X) D.sheafι V.val s = aV • u :=
    D.sheafι_app_sectionMk _ _
  let α : Γ(V.val.toScheme,⊤) := V.val.topIso.inv aV
  have hA : eA.hom ≫ (restrictFunctor V.val.ι).map (nativePulledIncludedIdeal f I) =
      (O V.val.toScheme).globalSectionsSmul α ≫ eC.hom := by
    have hS := actualSmallerOpenPullbackFrame_scalar f U.val V.val hVU I.sheafι eJ
      (frameUnit U.val) a (affineIdealFrame_coeff I U a ha hI)
    change eA.hom ≫ (restrictFunctor V.val.ι).map
      ((pullback f).map I.sheafι ≫ (pullbackUnitIso f).hom) =
      (O V.val.toScheme).globalSectionsSmul α ≫
        (eO.hom ≫ (restrictFunctor V.val.ι).map (pullbackUnitIso f).hom)
    rw [Functor.map_comp,← Category.assoc,hS,Category.assoc]
  have hB : eB.hom ≫ (restrictFunctor V.val.ι).map D.sheafι =
      (O V.val.toScheme).globalSectionsSmul α ≫ eC.hom := by
    change frameHom D.sheaf V.val s ≫ (restrictFunctor V.val.ι).map D.sheafι = _
    exact (frameHom_comp_native_restrict_map D.sheafι V.val s).trans
      ((congrArg (frameHom (O X) V.val) hDread).trans
        ((frameHom_scalar_coefficient (O X) V.val u aV).trans
          (congrArg (fun k => (O V.val.toScheme).globalSectionsSmul α ≫ k)
            (ambientCompatibleFrameSection_hom (O X) V.val eC))))
  have hα : IsRegular α := EPI.NativeSectionNaturality.regular_top V.val haV
  exact ⟨V.val,homOfLE hVT,hV,eA,eB,eC,α,α,hα,hα,hA,hB,rfl⟩

end EPI.ActualNativeRegularIdealPullback
