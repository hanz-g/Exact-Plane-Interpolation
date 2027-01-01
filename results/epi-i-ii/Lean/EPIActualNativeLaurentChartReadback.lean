import EPIActualAffineChartGlobalCoordinates
import EPIActualNativeHomRestrictLinear
import EPIActualNativeFramedCoefficientTransition

/-! The two canonical readbacks needed on an actual affine overlap: the
coefficient of a restricted framed morphism, and its change to the
actual affine ring specified by the scheme square. -/
noncomputable section
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open EPI.ActualAffineChartGlobalCoordinates EPI.ActualNativeHomScalar
open EPI.ActualNativeFramedCoefficientTransition
open scoped AlgebraicGeometry

namespace EPI.ActualNativeLaurentChartReadback
universe u
variable {X Y : Scheme.{u}}

private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem affineChartGlobalCoordinates_map_of_square {R S : Type u} [CommRing R] [CommRing S]
    (f : X ⟶ Y) (e : X ≅ Spec (CommRingCat.of S)) (i : Y ≅ Spec (CommRingCat.of R))
    (b : R →+* S) (h : e.inv ≫ f = Spec.map (CommRingCat.ofHom b) ≫ i.inv) :
    (affineChartGlobalCoordinates e).comp f.appTop.hom =
      b.comp (affineChartGlobalCoordinates i) := by
  let k : CommRingCat.of R ⟶ CommRingCat.of S := CommRingCat.ofHom b
  let r := Scheme.ΓSpecIso (CommRingCat.of R)
  let s := Scheme.ΓSpecIso (CommRingCat.of S)
  have hq : f.appTop ≫ e.inv.appTop = i.inv.appTop ≫ (Spec.map k).appTop :=
    (Scheme.Hom.comp_appTop e.inv f).symm.trans
      ((congrArg Scheme.Hom.appTop h).trans (Scheme.Hom.comp_appTop (Spec.map k) i.inv))
  have hS (z : Γ(Spec (CommRingCat.of R),⊤)) :
      s.hom ((Spec.map k).appTop z) = b (r.hom z) := by
    have N : (Spec.map k).appTop (r.inv (r.hom z)) = s.inv (b (r.hom z)) :=
      (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality k) (r.hom z)).symm
    have H : (Spec.map k).appTop z = s.inv (b (r.hom z)) :=
      (congrArg (fun x : Γ(Spec (CommRingCat.of R),⊤) => (Spec.map k).appTop x)
        (r.hom_inv_id_apply z)).symm.trans N
    exact (congrArg s.hom H).trans (s.inv_hom_id_apply _)
  apply RingHom.ext
  intro z
  exact (congrArg s.hom (ConcreteCategory.congr_hom hq z)).trans (hS (i.inv.appTop z))

def nativeRestrictFrame (f : X ⟶ Y) [IsOpenImmersion f] {A : Y.Modules} (a : O Y ≅ A) :
    O X ≅ A.restrict f :=
  (restrictUnitIso f).symm ≪≫ (restrictFunctor f).mapIso a

theorem actual_native_framed_coefficient_of_restriction (f : X ⟶ Y) [IsOpenImmersion f]
    {A B : Y.Modules} (m : A ⟶ B) (a : O Y ≅ A) (b : O Y ≅ B) :
    (O X).unitHomEquivTop ((nativeRestrictFrame f a).hom ≫ (restrictFunctor f).map m ≫
      (nativeRestrictFrame f b).inv) =
      f.appTop ((O Y).unitHomEquivTop (a.hom ≫ m ≫ b.inv)) := by
  let F := restrictFunctor f
  let u : F.obj (O Y) ≅ O X := restrictUnitIso f
  let c := (O Y).unitHomEquivTop (a.hom ≫ m ≫ b.inv)
  let r := f.appTop c
  let a' := nativeRestrictFrame f a
  let b' := nativeRestrictFrame f b
  have hcomp : F.map a.hom ≫ F.map m = F.map ((O Y).globalSectionsSmul c) ≫ F.map b.hom :=
    (F.map_comp a.hom m).symm.trans
      ((congrArg F.map (coefficient_comp_target_frame m a b)).trans
        (F.map_comp ((O Y).globalSectionsSmul c) b.hom))
  have hs : u.inv ≫ F.map ((O Y).globalSectionsSmul c) = (O X).globalSectionsSmul r ≫ u.inv :=
    (congrArg (fun z => u.inv ≫ z) (actual_restrict_map_globalSectionsSmul f (O Y) c)).trans
      (globalSectionsSmul_naturality u.inv r).symm
  have H : a'.hom ≫ F.map m = (O X).globalSectionsSmul r ≫ b'.hom :=
    (Category.assoc u.inv (F.map a.hom) (F.map m)).trans
      ((congrArg (fun z => u.inv ≫ z) hcomp).trans
        ((Category.assoc u.inv (F.map ((O Y).globalSectionsSmul c)) (F.map b.hom)).symm.trans
          ((congrArg (fun z => z ≫ F.map b.hom) hs).trans
            (Category.assoc ((O X).globalSectionsSmul r) u.inv (F.map b.hom)))))
  have h : a'.hom ≫ F.map m ≫ b'.inv = (O X).globalSectionsSmul r := by
    rw [← Category.assoc,H,Category.assoc,b'.hom_inv_id,Category.comp_id]
  change (O X).unitHomEquivTop (a'.hom ≫ F.map m ≫ b'.inv) = r
  refine (congrArg (O X).unitHomEquivTop h).trans ?_
  change ((O X).globalSectionsSmul r).app (⊤ : X.Opens) (1 : Γ(X,⊤)) = r
  exact (globalSectionsSmul_app_top_apply (O X) r (1 : Γ(X,⊤))).trans (mul_one r)

private def actualNativeRestrictChain {X : Scheme.{u}} {U V : X.Opens} (h : U ≤ V) :
    restrictFunctor V.ι ⋙ restrictFunctor (X.homOfLE h) ≅ restrictFunctor U.ι :=
  (restrictFunctorComp (X.homOfLE h) V.ι).symm ≪≫ restrictFunctorCongr (X.homOfLE_ι h)

/-- Same frame, compared into the direct restriction on the same
subopen by the canonical composition isomorphism. -/
def nativeDirectSubopenFrame {X : Scheme.{u}} {U V : X.Opens} (h : U ≤ V)
    (M : X.Modules) (e : O V.toScheme ≅ M.restrict V.ι) :
    O U.toScheme ≅ M.restrict U.ι :=
  nativeRestrictFrame (X.homOfLE h) e ≪≫ (actualNativeRestrictChain h).app M

theorem native_direct_subopen_frame_coefficient {X : Scheme.{u}} {U V : X.Opens} (h : U ≤ V)
    {A B : X.Modules} (m : A ⟶ B) (a : O V.toScheme ≅ A.restrict V.ι)
    (b : O V.toScheme ≅ B.restrict V.ι) :
    (O U.toScheme).unitHomEquivTop
      ((nativeDirectSubopenFrame h A a).hom ≫ (restrictFunctor U.ι).map m ≫
        (nativeDirectSubopenFrame h B b).inv) =
      (X.homOfLE h).appTop ((O V.toScheme).unitHomEquivTop
        (a.hom ≫ (restrictFunctor V.ι).map m ≫ b.inv)) := by
  let f := X.homOfLE h
  let P := restrictFunctor V.ι
  let Q := restrictFunctor f
  let S := restrictFunctor U.ι
  let C := actualNativeRestrictChain h
  let a' := nativeRestrictFrame f a
  let b' := nativeRestrictFrame f b
  have hC : Q.map (P.map m) ≫ C.hom.app B = C.hom.app A ≫ S.map m :=
    C.hom.naturality m
  have hM : (nativeDirectSubopenFrame h A a).hom ≫ S.map m ≫
      (nativeDirectSubopenFrame h B b).inv = a'.hom ≫ Q.map (P.map m) ≫ b'.inv := by
    change (a'.hom ≫ C.hom.app A) ≫ S.map m ≫ (C.inv.app B ≫ b'.inv) = _
    calc
      _ = a'.hom ≫ ((C.hom.app A ≫ S.map m) ≫ C.inv.app B) ≫ b'.inv := by
        simp only [Category.assoc]
      _ = a'.hom ≫ ((Q.map (P.map m) ≫ C.hom.app B) ≫ C.inv.app B) ≫ b'.inv :=
        congrArg (fun z => a'.hom ≫ (z ≫ C.inv.app B) ≫ b'.inv) hC.symm
      _ = _ := by
        have hid : C.hom.app B ≫ C.inv.app B = 𝟙 (Q.obj (P.obj B)) := (C.app B).hom_inv_id
        have hM' : (Q.map (P.map m) ≫ C.hom.app B) ≫ C.inv.app B = Q.map (P.map m) :=
          (Category.assoc (Q.map (P.map m)) (C.hom.app B) (C.inv.app B)).trans
            ((congrArg (fun z : Q.obj (P.obj B) ⟶ Q.obj (P.obj B) => Q.map (P.map m) ≫ z) hid).trans
              (Category.comp_id (Q.map (P.map m))))
        exact congrArg (fun z : Q.obj (P.obj A) ⟶ Q.obj (P.obj B) => a'.hom ≫ z ≫ b'.inv) hM'
  exact (congrArg (O U.toScheme).unitHomEquivTop hM).trans
    (actual_native_framed_coefficient_of_restriction f (P.map m) a b)

end EPI.ActualNativeLaurentChartReadback
