import EPIPaperICommonLiftTransition

/-! A first order comparison induces the transition used by all symmetric power degrees and contact orders simultaneously. -/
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



def Local.transition (i : P ⟶ C.region) (i' : P ⟶ C'.region)
    (j : W ⟶ C.ambient) (j' : W ⟶ C'.ambient) (a : P ≤ g ⁻¹ᵁ W)
    (e : IsAffineOpen P) (t : Nonempty P) (c z : Γ(X,W)) (d : Γ(Y,P))
    (n : (C'.frame.restrict j').section₀ = c • (C.frame.restrict j).section₀)
    (l : D.E.presheaf.map j.op C.equation = D.E.presheaf.map j'.op C'.equation +
      X.presheaf.map W.leTop.op ε • z • (C.frame.restrict j).section₀)
    (k : (w'.restrict i').section₀ = d • (w.restrict i).section₀) :
    Transition (C.chart p hg Q w) (C'.chart p hg Q w') P where
  toRef := i
  toLocal := i'
  affine := e
  live := t
  lead := g.appLE W P a c
  off := g.appLE W P a z
  twist := d
  vector := C.on_overlap p hg Q w C' w' i i' j j' a c z n l
  line := k

end
end EPI.Incidence.Coble.TwoWeights.Lift
