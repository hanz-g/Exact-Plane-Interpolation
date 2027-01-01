import EPIPaperICommonLiftCoefficient

/-! A comparison with an extension with the two endpoint morphisms retained. -/
namespace EPI.Incidence.Coble.TwoWeights.Lift
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open EPI.ActualNormalConnecting EPI.ActualNormalConnecting.LineExtension
open scoped AlgebraicGeometry
universe u
open BinaryFrame EPI.ExtRow
variable {X Y : Scheme.{u}} {U : X.Opens} {O : Y.Opens} {A B : X.Modules}
  (D : ExtRow A A) (b : B ⟶ A) (g : Y ⟶ X) (h : O ≤ g ⁻¹ᵁ U)


variable {ε : Γ(X,⊤)} (p : globalSectionsSmul D.E ε = D.p ≫ D.i)
  (hg : g.appTop ε = 0) (L : InvertibleSheaf Y)
  (r : (pullback g).obj A ≅ L.obj.dual)

variable (T : Thickening ε B) (R : Rows L)


structure Square where
  map : (pullback g).obj (D.along b).E ≅ (twist L).obj R.E
  left : (pullback g).map (D.along b).i ≫ map.hom =
    (r.hom ≫ (unitor L).inv) ≫ (twist L).map R.i
  right : map.hom ≫ (twist L).map R.p ≫ (back g L).hom ≫ (pullback g).map T.p =
    (pullback g).map (D.along b).p

theorem unitor_one (w : Γ((pullback g).obj A,O)) :
    (unitor L).inv.app O (r.hom.app O w) =
      tmulRight (𝟙_ Y.Modules) (L:=L.dual.obj) (U:=O)
        ((toDual g L r).hom.app O w) (1 : Γ(Y,O)) := by
  apply (ConcreteCategory.bijective_of_isIso ((λ_ L.dual.obj).hom.app O)).injective
  let e := (toDual g L r).hom.app O w
  have f : (λ_ L.dual.obj).hom.app O ((λ_ L.dual.obj).inv.app O e) = e :=
    congrArg (fun m => (m : L.dual.obj ⟶ L.dual.obj).app O e) (λ_ L.dual.obj).inv_hom_id
  exact f.trans ((leftUnitor_hom_app_tmulRight (L:=L.dual.obj) (U:=O)
    (1 : Γ(Y,O)) e).trans (one_smul Γ(Y,O) e)).symm

variable {D b g L r T R} (Q : Square D b g L r T R)

theorem Square.left_read (w : Γ((pullback g).obj A,O)) :
    Q.map.hom.app O (((pullback g).map (D.along b).i).app O w) =
      tmulRight R.E (L:=L.dual.obj) (U:=O) ((toDual g L r).hom.app O w)
        (R.i.app O (1 : Γ(Y,O))) := by
  have f := congrArg (fun a => (a : (pullback g).obj A ⟶ (twist L).obj R.E).app O w) Q.left
  refine f.trans ?_
  exact (congrArg (((twist L).map R.i).app O) (unitor_one g L r w)).trans
    (whiskerRight_app_tmulRight (unitLine Y) (L:=L.dual.obj) (U:=O) R.i ((toDual g L r).hom.app O w) (1 : Γ(Y,O)))

end
end EPI.Incidence.Coble.TwoWeights.Lift
