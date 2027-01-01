import EPIPaperICommonLiftAdapted

/-! Changing the ambient lift by ε times the ambient frame gives the off-diagonal entry after restriction. -/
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


theorem Square.forward_change (n : LineFrame D.E U) {s t : Γ((D.along b).E,U)}
    (z : Γ(X,U))
    (l : (first D b).app U s =
      (first D b).app U t + X.presheaf.map U.leTop.op ε • z • n.section₀)
    (k : (D.along b).p.app U s = (D.along b).p.app U t) :
    Q.forward h s = Q.forward h t + g.appLE U O h z •
      twistFrame R.E (generator D g h p hg L r n) (R.i.app O (1 : Γ(Y,O))) := by
  let w := g.pullbackSectionsLE A U O h (D.p.app U n.section₀)
  let y := ((pullback g).map (D.along b).i).app O w
  let F : Γ((pullback g).obj (D.along b).E,O) →ₗ[Γ(Y,O)] Γ(R.E ⊗ L.dual.obj,O) :=
    ((sectionsFunctor O).map Q.map.hom).hom
  have c : F y = twistFrame R.E (generator D g h p hg L r n) (R.i.app O (1 : Γ(Y,O))) := by
    refine (Q.left_read w).trans ?_
    exact congrArg (fun a : Γ(L.dual.obj,O) =>
      tmulRight R.E (L:=L.dual.obj) (U:=O) a (R.i.app O (1 : Γ(Y,O))))
        (generator_read D g h p hg L r n).symm
  refine (congrArg F (pulled_change D b g h p n.section₀ z l k)).trans ?_
  change F (_ + (show Γ(Y,O) from g.appLE U O h z) • y) = _
  rw [_root_.map_add,_root_.map_smul,c]
  rfl

end
end EPI.Incidence.Coble.TwoWeights.Lift
