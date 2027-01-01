import EPIPaperICommonLiftLocalData

/-! Both components of a local section and its two basis vectors on smaller opens. -/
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
variable {P : Y.Opens} {W : X.Opens} {H : Y.Modules}
variable (C : Local D b g T) (w : LineFrame H C.region)



theorem Local.first_restrict (j : W ⟶ C.ambient) :
    (first D b).app W ((D.along b).E.presheaf.map j.op C.pair) =
      D.E.presheaf.map j.op C.equation :=
  (Hom.naturality_apply (first D b) j C.pair).trans
    (congrArg (D.E.presheaf.map j.op) C.first_pair)

theorem Local.second_restrict (j : W ⟶ C.ambient) :
    (D.along b).p.app W ((D.along b).E.presheaf.map j.op C.pair) =
      T.p.app W (1 : Γ(X,W)) :=
  (Hom.naturality_apply _ j C.pair).trans
    ((congrArg (B.presheaf.map j.op) C.second_pair).trans
      ((Hom.naturality_apply T.p j (1 : Γ(X,C.ambient))).symm.trans
        (congrArg (T.p.app W) (_root_.map_one (baseMap j)))))

theorem Local.first_vector (i : P ⟶ C.region) :
    shrink R.E i ((C.chart p hg Q w).pair false) = R.i.app P (1 : Γ(Y,P)) := by
  have t : (C.chart p hg Q w).pair false = R.i.app C.region (1 : Γ(Y,C.region)) :=
    (C.chart p hg Q w).good.includes.symm
  exact (congrArg (shrink R.E i) t).trans
    ((Hom.naturality_apply R.i i (1 : Γ(Y,C.region))).symm.trans
      (congrArg (R.i.app P) (_root_.map_one (baseMap i))))

theorem Local.second_vector (i : P ⟶ C.region) (j : W ⟶ C.ambient) (a : P ≤ g ⁻¹ᵁ W) :
    twistFrame R.E (generator D g a p hg L r (C.frame.restrict j))
      (shrink R.E i ((C.chart p hg Q w).pair true)) =
        Q.forward a ((D.along b).E.presheaf.map j.op C.pair) := by
  rw [C.chart_top]
  exact Q.restrict_lift C.inside p hg i j a C.frame C.pair

end
end EPI.Incidence.Coble.TwoWeights.Lift
