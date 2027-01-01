import EPIActualPullbackFrameScalar

/-! Frame transport and coefficient identity on any true smaller
source open, using the actual resLE morphism. No affine inference or
flatness of the scheme arrow is used here. -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules EPI.ActualPullbackOpenFrame
open scoped AlgebraicGeometry

namespace EPI.ActualSmallerOpenPullbackFrame
universe u
variable {X Y : Scheme.{u}}

private abbrev O (T : Scheme.{u}) : T.Modules := SheafOfModules.unit T.ringCatSheaf

def actualSmallerOpenPullbackComparison (f : X ⟶ Y) (U : Y.Opens) (V : X.Opens)
    (h : V ≤ f ⁻¹ᵁ U) :
    restrictFunctor U.ι ⋙ pullback (f.resLE U V h) ≅ pullback f ⋙ restrictFunctor V.ι :=
  Functor.isoWhiskerRight (restrictFunctorIsoPullback U.ι) (pullback (f.resLE U V h)) ≪≫
    pullbackComp (f.resLE U V h) U.ι ≪≫ pullbackCongr (Scheme.Hom.resLE_comp_ι f h) ≪≫
    (pullbackComp V.ι f).symm ≪≫
    Functor.isoWhiskerLeft (pullback f) ((restrictFunctorIsoPullback V.ι).symm)

def actualSmallerOpenPullbackFrame (f : X ⟶ Y) (U : Y.Opens) (V : X.Opens)
    (h : V ≤ f ⁻¹ᵁ U) (M : Y.Modules) (e : O U.toScheme ≅ M.restrict U.ι) :
    O V.toScheme ≅ ((pullback f).obj M).restrict V.ι :=
  (pullbackUnitIso (f.resLE U V h)).symm ≪≫
    (pullback (f.resLE U V h)).mapIso e ≪≫ (actualSmallerOpenPullbackComparison f U V h).app M

theorem resLE_pull_actual_coefficient (f : X ⟶ Y) (U : Y.Opens) (V : X.Opens)
    (h : V ≤ f ⁻¹ᵁ U) (a : Γ(Y,U)) :
    (f.resLE U V h).appTop (U.topIso.inv a) = V.topIso.inv (f.appLE U V h a) := by
  have hApp : (f.resLE U V h).appTop = U.topIso.hom ≫ f.appLE U V h ≫ V.topIso.inv :=
    Scheme.Hom.resLE_app_top f h
  have hVal := ConcreteCategory.congr_hom hApp (U.topIso.inv a)
  exact hVal.trans (congrArg (fun b : Γ(Y,U) => V.topIso.inv (f.appLE U V h b))
    (U.topIso.inv_hom_id_apply a))

theorem actualSmallerOpenPullbackFrame_scalar (f : X ⟶ Y) (U : Y.Opens) (V : X.Opens)
    (h : V ≤ f ⁻¹ᵁ U) {A B : Y.Modules} (m : A ⟶ B)
    (eA : O U.toScheme ≅ A.restrict U.ι) (eB : O U.toScheme ≅ B.restrict U.ι)
    (a : Γ(Y,U))
    (hm : eA.hom ≫ (restrictFunctor U.ι).map m =
      (O U.toScheme).globalSectionsSmul (U.topIso.inv a) ≫ eB.hom) :
    (actualSmallerOpenPullbackFrame f U V h A eA).hom ≫
        (restrictFunctor V.ι).map ((pullback f).map m) =
      (O V.toScheme).globalSectionsSmul (V.topIso.inv (f.appLE U V h a)) ≫
        (actualSmallerOpenPullbackFrame f U V h B eB).hom := by
  let g := f.resLE U V h
  let P := pullback g
  let C := actualSmallerOpenPullbackComparison f U V h
  let c : O V.toScheme ⟶ P.obj (O U.toScheme) := (pullbackUnitIso g).inv
  let aU := (restrictFunctor U.ι).map m
  let aV := (restrictFunctor V.ι).map ((pullback f).map m)
  let s := (O V.toScheme).globalSectionsSmul (g.appTop (U.topIso.inv a))
  let t := (O U.toScheme).globalSectionsSmul (U.topIso.inv a)
  have hnat : P.map aU ≫ C.hom.app B = C.hom.app A ≫ aV := C.hom.naturality m
  have hp : P.map t = (P.obj (O U.toScheme)).globalSectionsSmul (g.appTop (U.topIso.inv a)) :=
    pullback_map_globalSectionsSmul g _ (U.topIso.inv a)
  have hc : c ≫ P.map t = s ≫ c :=
    (congrArg (fun b => c ≫ b) hp).trans
      (globalSectionsSmul_naturality c (g.appTop (U.topIso.inv a))).symm
  have hsc : s = (O V.toScheme).globalSectionsSmul (V.topIso.inv (f.appLE U V h a)) :=
    congrArg (O V.toScheme).globalSectionsSmul (resLE_pull_actual_coefficient f U V h a)
  change (c ≫ P.map eA.hom ≫ C.hom.app A) ≫ aV = _ ≫ (c ≫ P.map eB.hom ≫ C.hom.app B)
  rw [← hsc]
  calc
    _ = c ≫ P.map (eA.hom ≫ aU) ≫ C.hom.app B := by
      rw [Functor.map_comp]
      simp only [Category.assoc]
      rw [hnat]
    _ = c ≫ P.map (t ≫ eB.hom) ≫ C.hom.app B :=
      congrArg (fun k => c ≫ P.map k ≫ C.hom.app B) hm
    _ = (c ≫ P.map t) ≫ P.map eB.hom ≫ C.hom.app B := by
      rw [Functor.map_comp]
      simp only [Category.assoc]
    _ = s ≫ (c ≫ P.map eB.hom ≫ C.hom.app B) := by
      rw [hc,Category.assoc]

end EPI.ActualSmallerOpenPullbackFrame
