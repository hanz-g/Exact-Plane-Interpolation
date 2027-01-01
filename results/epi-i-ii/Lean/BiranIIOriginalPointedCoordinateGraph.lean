import BiranIIPointedEtaleGraphRoster
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! The pointed inverse graph for the original pair of coordinates
(t*q₀,t*q₁). The coordinate arrow and selected rational point must be the
supplied actual arrows; no new point, coordinate chart or Vᵢ is asserted. -/
namespace BiranII.OriginalPointedCoordinateGraph
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.PointedEtaleGraphRoster
set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]

local notation "P" => MvPolynomial (Fin 2) k

def coordinateGraphRing (q : Fin 2 → k) : P →+* Polynomial k :=
  (MvPolynomial.aeval (fun a => Polynomial.C (q a) * Polynomial.X)).toRingHom

theorem coordinate_graph_ring_X (q : Fin 2 → k) (a : Fin 2) :
    coordinateGraphRing q (MvPolynomial.X a) = Polynomial.C (q a) * Polynomial.X :=
  MvPolynomial.aeval_X _ _

private theorem coordinate_graph_ring_C (q : Fin 2 → k) (r : k) :
    coordinateGraphRing q (MvPolynomial.C r) = Polynomial.C r :=
  MvPolynomial.aeval_C _ _

def coordinateGraph (q : Fin 2 → k) : Spec (.of (Polynomial k)) ⟶ Spec (.of P) :=
  Spec.map (CommRingCat.ofHom (coordinateGraphRing q))

def parameterZero : Spec (.of k) ⟶ Spec (.of (Polynomial k)) :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : k)))

variable {B : Type u} [CommRing B] [Algebra k B]

private theorem pointed_coordinate_graph_ring_comp
    (coord : P →ₐ[k] B) (evalAtMark : B →ₐ[k] k) (q : Fin 2 → k)
    (hzero : ∀ axis : Fin 2, evalAtMark (coord (MvPolynomial.X axis)) = 0) :
    evalAtMark.toRingHom.comp coord.toRingHom = (Polynomial.evalRingHom (0 : k)).comp (coordinateGraphRing q) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    have hc : coord (MvPolynomial.C c) = algebraMap k B c := coord.commutes c
    have hr : evalAtMark (algebraMap k B c) = c := evalAtMark.commutes c
    change evalAtMark (coord (MvPolynomial.C c)) = Polynomial.eval 0 (coordinateGraphRing q (MvPolynomial.C c))
    rw [hc, hr, coordinate_graph_ring_C, Polynomial.eval_C]
  · intro a
    change evalAtMark (coord (MvPolynomial.X a)) = Polynomial.eval 0 (coordinateGraphRing q (MvPolynomial.X a))
    rw [hzero a, coordinate_graph_ring_X, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, mul_zero]

theorem pointed_coordinate_graph_at_original_zero
    (coord : P →ₐ[k] B) (evalAtMark : B →ₐ[k] k) (q : Fin 2 → k)
    (hzero : ∀ axis : Fin 2, evalAtMark (coord (MvPolynomial.X axis)) = 0) :
    Spec.map (CommRingCat.ofHom evalAtMark.toRingHom) ≫ Spec.map (CommRingCat.ofHom coord.toRingHom) =
      parameterZero ≫ coordinateGraph q := by
  calc
    _ = Spec.map (CommRingCat.ofHom (evalAtMark.toRingHom.comp coord.toRingHom)) :=
      (Spec.map_comp (CommRingCat.ofHom coord.toRingHom) (CommRingCat.ofHom evalAtMark.toRingHom)).symm
    _ = Spec.map (CommRingCat.ofHom
          ((Polynomial.evalRingHom (0 : k)).comp (coordinateGraphRing q))) :=
      congrArg (fun e : P →+* k => Spec.map (CommRingCat.ofHom e))
        (pointed_coordinate_graph_ring_comp coord evalAtMark q hzero)
    _ = _ := Spec.map_comp (CommRingCat.ofHom (coordinateGraphRing q))
      (CommRingCat.ofHom (Polynomial.evalRingHom (0 : k)))

def pointedOriginalCoordinateGraph
    (coord : P →ₐ[k] B) (evalAtMark : B →ₐ[k] k) (q : Fin 2 → k)
    (hzero : ∀ axis : Fin 2, evalAtMark (coord (MvPolynomial.X axis)) = 0)
    [Etale (Spec.map (CommRingCat.ofHom coord.toRingHom))] :
    PointedEtaleOver (parameterZero (k := k)) :=
  pointedInverseGraph parameterZero (Spec.map (CommRingCat.ofHom coord.toRingHom))
    (coordinateGraph q) (Spec.map (CommRingCat.ofHom evalAtMark.toRingHom))
    (pointed_coordinate_graph_at_original_zero coord evalAtMark q hzero)

theorem pointed_original_coordinate_graph_to_labeled_point
    (coord : P →ₐ[k] B) (evalAtMark : B →ₐ[k] k) (q : Fin 2 → k)
    (hzero : ∀ axis : Fin 2, evalAtMark (coord (MvPolynomial.X axis)) = 0)
    [Etale (Spec.map (CommRingCat.ofHom coord.toRingHom))] :
    (pointedOriginalCoordinateGraph coord evalAtMark q hzero).point ≫
      pullback.fst (Spec.map (CommRingCat.ofHom coord.toRingHom)) (coordinateGraph q) =
        Spec.map (CommRingCat.ofHom evalAtMark.toRingHom) :=
  pointed_inverse_graph_to_original_point parameterZero (Spec.map (CommRingCat.ofHom coord.toRingHom))
    (coordinateGraph q) (Spec.map (CommRingCat.ofHom evalAtMark.toRingHom))
    (pointed_coordinate_graph_at_original_zero coord evalAtMark q hzero)

end
end BiranII.OriginalPointedCoordinateGraph
