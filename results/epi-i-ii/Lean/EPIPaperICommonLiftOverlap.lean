import EPIPaperICommonLiftCocycle

/-! Restrict the comparison, the lifted section and the frame across a smaller ambient open and a smaller open in the curve. -/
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
variable {P : Y.Opens} {W : X.Opens}



theorem restrict_map {M : X.Modules} {N : Y.Modules} (m : (pullback g).obj M ⟶ N)
    (i : P ⟶ O) (j : W ⟶ U) (a : P ≤ g ⁻¹ᵁ W) (s : Γ(M,U)) :
    N.presheaf.map i.op (m.app O (g.pullbackSectionsLE M U O h s)) =
      m.app P (g.pullbackSectionsLE M W P a (M.presheaf.map j.op s)) := by
  exact (Hom.naturality_apply m i _).symm.trans (congrArg (m.app P)
    ((g.presheaf_map_pullbackSectionsLE M U O h i s).trans
      (g.pullbackSectionsLE_map M U P (i.le.trans h) j a s).symm))

theorem generator_restrict (i : P ⟶ O) (j : W ⟶ U) (a : P ≤ g ⁻¹ᵁ W) (n : LineFrame D.E U) :
    ((generator D g h p hg L r n).restrict i).section₀ =
      (generator D g a p hg L r (n.restrict j)).section₀ :=
  restrict_map h (baseIso D g p hg ≪≫ toDual g L r).hom i j a n.section₀

theorem Square.restrict_forward (i : P ⟶ O) (j : W ⟶ U) (a : P ≤ g ⁻¹ᵁ W)
    (s : Γ((D.along b).E,U)) :
    (R.E ⊗ L.dual.obj).presheaf.map i.op (Q.forward h s) =
      Q.forward a ((D.along b).E.presheaf.map j.op s) :=
  restrict_map h Q.map.hom i j a s

theorem Square.restrict_lift (i : P ⟶ O) (j : W ⟶ U) (a : P ≤ g ⁻¹ᵁ W)
    (n : LineFrame D.E U) (s : Γ((D.along b).E,U)) :
    twistFrame R.E (generator D g a p hg L r (n.restrict j))
      (shrink R.E i (Q.liftSection h (generator D g h p hg L r n) s)) =
        Q.forward a ((D.along b).E.presheaf.map j.op s) := by
  refine Eq.trans ?_ (Q.restrict_forward h i j a s)
  rw [← Q.recover h (generator D g h p hg L r n),map_tmulRight]
  exact congrArg (fun e : Γ(L.dual.obj,P) =>
    tmulRight R.E (L:=L.dual.obj) (U:=P) e
      (shrink R.E i (Q.liftSection h (generator D g h p hg L r n) s)))
        (generator_restrict h p hg i j a n).symm

end
end EPI.Incidence.Coble.TwoWeights.Lift
