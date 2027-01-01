import EPIPaperICommonLiftComponents

/-! The change of adapted bases on a common open is read from two equations and two generating sections in the first order family. -/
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

variable (C' : Local D b g T) (w' : LineFrame H C'.region)



theorem Local.on_overlap (i : P ⟶ C.region) (i' : P ⟶ C'.region)
    (j : W ⟶ C.ambient) (j' : W ⟶ C'.ambient) (a : P ≤ g ⁻¹ᵁ W)
    (c z : Γ(X,W))
    (n : (C'.frame.restrict j').section₀ = c • (C.frame.restrict j).section₀)
    (d : D.E.presheaf.map j.op C.equation = D.E.presheaf.map j'.op C'.equation +
      X.presheaf.map W.leTop.op ε • z • (C.frame.restrict j).section₀) :
    shrink R.E i ((C.chart p hg Q w).pair true) =
      g.appLE W P a c • shrink R.E i' ((C'.chart p hg Q w').pair true) +
      g.appLE W P a z • shrink R.E i' ((C'.chart p hg Q w').pair false) := by
  let u := generator D g a p hg L r (C.frame.restrict j)
  let v := generator D g a p hg L r (C'.frame.restrict j')
  have k : v.section₀ = g.appLE W P a c • u.section₀ :=
    generator_scale a p hg _ _ c n
  refine compare_tensors u v _ _ _ (g.appLE W P a c) (g.appLE W P a z) k ?_
  have r₀ := C.second_vector p hg Q w i j a
  have r₁ := C'.second_vector p hg Q w' i' j' a
  refine r₀.trans ?_
  rw [show twistFrame R.E v _ = _ from r₁,C'.first_vector]
  refine Q.forward_change a p hg _ z ?_ ?_
  · rw [C.first_restrict,C'.first_restrict]
    exact d
  · exact (C.second_restrict j).trans (C'.second_restrict j').symm

end
end EPI.Incidence.Coble.TwoWeights.Lift
