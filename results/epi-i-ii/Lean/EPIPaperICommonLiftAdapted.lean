import EPIPaperICommonLiftOne

/-! A lift whose second component is one gives an adapted basis on the actual conormal extension. -/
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


def Square.liftSection (e : LineFrame L.dual.obj O) (s : Γ((D.along b).E,U)) :
    Γ(R.E,O) :=
  (twistFrame R.E e).symm (Q.forward h s)

theorem Square.recover (e : LineFrame L.dual.obj O) (s : Γ((D.along b).E,U)) :
    tmulRight R.E (L:=L.dual.obj) (U:=O) e.section₀ (Q.liftSection h e s) =
      Q.forward h s :=
  (twistFrame R.E e).apply_symm_apply _

include hg in
theorem Square.adapted (a : IsAffineOpen O) (e : LineFrame L.dual.obj O)
    (s : Γ((D.along b).E,U)) (hs : (D.along b).p.app U s = T.p.app U (1 : Γ(X,U))) :
    ∃ d : Pair R.E O, Adapted R.i R.p (unitFrame O) d ∧ d true = Q.liftSection h e s := by
  let y := Q.liftSection h e s
  let t := (unitFrame O).via (trivialization L)
  have k : tmulRight L.obj (L:=L.dual.obj) (U:=O) e.section₀ (R.p.app O y) = t.section₀ :=
    (whiskerRight_app_tmulRight R.E (L:=L.dual.obj) (U:=O) R.p e.section₀ y).symm.trans
      ((congrArg (((twist L).map R.p).app O) (Q.recover h e s)).trans
        (Q.right_read h hg s hs))
  exact BinaryFrame.adapted R.short a (unitFrame O)
    (e.untwist t (R.p.app O y) k) y rfl

end
end EPI.Incidence.Coble.TwoWeights.Lift
