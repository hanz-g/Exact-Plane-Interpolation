import EPIPaperICommonLiftEndpoints

/-! The image of a local lift projects to the distinguished unit, with no invertible ambiguity. -/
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

variable {D b g L r T R} (Q : Square D b g L r T R)


def Square.forward (s : Γ((D.along b).E,U)) : Γ(R.E ⊗ L.dual.obj,O) :=
  Q.map.hom.app O (g.pullbackSectionsLE (D.along b).E U O h s)

include hg in
theorem Square.right_read (s : Γ((D.along b).E,U))
    (hs : (D.along b).p.app U s = T.p.app U (1 : Γ(X,U))) :
    ((twist L).map R.p).app O (Q.forward h s) =
      (trivialization L).hom.app O (1 : Γ(Y,O)) := by
  let x := g.pullbackSectionsLE (D.along b).E U O h s
  let z := g.pullbackSectionsLE (unitLine X) U O h (1 : Γ(X,U))
  have k : ((pullback g).map (D.along b).p).app O x =
      ((pullback g).map T.p).app O z :=
    (g.pullbackSectionsLE_naturality (D.along b).E U O h (D.along b).p s).trans
      ((congrArg (g.pullbackSectionsLE B U O h) hs).trans
        (g.pullbackSectionsLE_naturality (unitLine X) U O h T.p _).symm)
  have v := congrArg (fun a =>
    (a : (pullback g).obj (D.along b).E ⟶ (pullback g).obj B).app O x) Q.right
  have : IsIso ((pullback g).map T.p) := T.coefficient g hg
  have m : (back g L).hom.app O (((twist L).map R.p).app O (Q.forward h s)) = z :=
    (ConcreteCategory.bijective_of_isIso (((pullback g).map T.p).app O)).injective (v.trans k)
  have inv (a : Γ((twist L).obj L.obj,O)) :
      (back g L).inv.app O ((back g L).hom.app O a) = a :=
    congrArg (fun f => (f : (twist L).obj L.obj ⟶ (twist L).obj L.obj).app O a) (back g L).hom_inv_id
  exact (inv _).symm.trans ((congrArg ((back g L).inv.app O) m).trans
    (congrArg ((trivialization L).hom.app O) (pull_one g h)))

end
end EPI.Incidence.Coble.TwoWeights.Lift
