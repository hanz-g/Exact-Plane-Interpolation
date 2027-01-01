import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Ideal.Maps

namespace PlanarI.V04.PointJet
open MvPolynomial
noncomputable section

variable {σ R : Type*} [CommRing R]

/-- The actual shift of affine coordinate functions x_i ↦ x_i + a_i. -/
def translateMap (a : σ → R) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  MvPolynomial.aeval (fun i => X i + C (a i))

theorem translateMap_X (a : σ → R) (i : σ) :
    translateMap a (X i) = X i + C (a i) := MvPolynomial.aeval_X _ _

theorem translateMap_C (a : σ → R) (c : R) :
    translateMap a (C c) = C c := by
  rw [translateMap, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]

private theorem translate_comp_neg (a : σ → R) :
    (translateMap a).comp (translateMap (fun i => -(a i))) =
    AlgHom.id R (MvPolynomial σ R) := by
  apply MvPolynomial.algHom_ext
  intro i
  change translateMap a (translateMap (fun i => -(a i)) (X i)) = X i
  simp only [translateMap_X,map_add,translateMap_C,map_neg]
  exact add_neg_cancel_right _ _

private theorem neg_comp_translate (a : σ → R) :
    (translateMap (fun i => -(a i))).comp (translateMap a) =
    AlgHom.id R (MvPolynomial σ R) := by
  apply MvPolynomial.algHom_ext
  intro i
  change translateMap (fun i => -(a i)) (translateMap a (X i)) = X i
  simp only [translateMap_X,map_add,translateMap_C,map_neg,add_assoc,neg_add_cancel,add_zero]

def translate (a : σ → R) : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R :=
  AlgEquiv.ofAlgHom (translateMap a) (translateMap (fun i => -(a i)))
    (translate_comp_neg a) (neg_comp_translate a)

@[simp]
theorem translate_X (a : σ → R) (i : σ) :
    translate a (X i) = X i + C (a i) := translateMap_X a i

@[simp]
theorem translate_C (a : σ → R) (c : R) :
    translate a (C c) = C c := translateMap_C a c

theorem translate_inverse_X (a : σ → R) (i : σ) :
    (translate a).symm (X i) = X i + C (-(a i)) :=
  translateMap_X (fun j => -(a j)) i

theorem eval_zero_comp_translate (a : σ → R) :
    (MvPolynomial.aeval (fun _ : σ => (0 : R))).comp
      (translate a).toAlgHom = MvPolynomial.aeval a := by
  apply MvPolynomial.algHom_ext
  intro i
  change MvPolynomial.aeval (fun _ : σ => (0 : R)) (translate a (X i)) =
      MvPolynomial.aeval a (X i)
  simp

def pointIdeal (a : σ → R) : Ideal (MvPolynomial σ R) :=
  RingHom.ker (MvPolynomial.eval a)

theorem eval_zero_translate (a : σ → R) (p : MvPolynomial σ R) :
    MvPolynomial.eval (fun _ : σ => (0 : R)) (translate a p) = MvPolynomial.eval a p :=
  congrArg (fun f : MvPolynomial σ R →ₐ[R] R => f p) (eval_zero_comp_translate a)

/-- This first endpoint identifies the genuine point-evaluation kernels.
It holds before invoking the coefficient description of ideal powers. -/
theorem translate_mem_origin_iff (a : σ → R) (p : MvPolynomial σ R) :
    translate a p ∈ pointIdeal (fun _ : σ => (0 : R)) ↔ p ∈ pointIdeal a := by
  change MvPolynomial.eval (fun _ : σ => (0 : R)) (translate a p) = 0 ↔
      MvPolynomial.eval a p = 0
  rw [eval_zero_translate]

end

end PlanarI.V04.PointJet
