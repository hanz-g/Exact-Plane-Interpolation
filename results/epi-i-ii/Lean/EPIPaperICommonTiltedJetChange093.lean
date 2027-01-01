import EPIPaperICommonSymmetricDirectionIntrinsic
import EPIPaperICommonSymmetricPolynomialShift
import EPIPaperICommonSymmetricPolynomialDetection
import Mathlib.LinearAlgebra.Transvection.Basic

/-! I, Lemma 8.1. Polynomial coordinate change for an arbitrary direction on the third neighbourhood. -/

namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
universe u v
open Module Filter

section
/-! Independent directions in an affine frame agree modulo the third power. -/
open Polynomial
variable {A : Type u} [CommRing A] {V : ModuleCat.{u} A}
  {m : ℕ} {I : Ideal A} {w : ℕ → ℕ}
namespace TiltedJet

/-- Change the first generator to its graph, leaving the complementary
vector fixed. This uses a transvection over the affine coordinate ring. -/
def tilt (b : Module.Basis Bool A V) (r : A) : Module.Basis Bool A V :=
  b.map (LinearEquiv.transvection (f:=b.coord false) (v:=r • b true) (by simp))

theorem false_vec (b : Module.Basis Bool A V) (r : A) :
    tilt b r false = b false + r • b true := by
  simp [tilt,LinearMap.transvection.apply]

theorem true_vec (b : Module.Basis Bool A V) (r : A) :
    tilt b r true = b true := by
  simp [tilt,LinearMap.transvection.apply]

theorem zero (b : Module.Basis Bool A V) : tilt b 0 = b := by
  ext i
  cases i
  · rw [false_vec,zero_smul,add_zero]
  · exact true_vec b _

theorem express (b : Module.Basis Bool A V) (y z : A) :
    tilt b y false = tilt b z false + (y - z) • tilt b z true := by
  rw [false_vec,false_vec,true_vec,sub_smul]
  abel

theorem entry (b : Module.Basis Bool A V) (y z : A) :
    (tilt b z).repr (tilt b y false) true = y-z := by
  rw [express b y z]
  simp

theorem congruent (a : Monotone w) (s : ∀ i, w (i+1) ≤ w i + 3)
    (b : Module.Basis Bool A V) {y z : A} (h : y - z ∈ I ^ 3)
    {v x : Fin (m+1) → A} (e : write (tilt b y) m v = write (tilt b z) m x) :
    v ∈ flag I w m ↔ x ∈ flag I w m :=
  direction_iff a s _ _ (by rw [entry];exact h) e
end TiltedJet
end

section
/-! Read the independent rank test by homogeneous substitution. -/
open Polynomial
variable {A : Type u} [CommRing A] {V : ModuleCat.{u} A}
  {m : ℕ} {I : Ideal A} {w : ℕ → ℕ}
namespace TiltedJet

/-- Changing the distinguished generator is homogeneous substitution
in the first argument. This identity does not use a power series or
division by a coefficient. -/
theorem form_eq (b : Module.Basis Bool A V) (r : A)
    {v y : Fin (m+1) → A} (e : write b m v = write (tilt b r) m y) :
    form C 1 X y = form C (1 + C (-r) * X) X v := by
  let a := tilt b r
  have f : b false = a false + (-r) • a true := by
    dsimp only [a]
    rw [false_vec,true_vec,neg_smul]
    abel
  have g : b true = a true := (true_vec b r).symm
  have l : substPair a 1 (X : A[X]) (SymmetricAlgebra.ι A V (b false)) = 1 + C (-r) * X := by
    rw [f,map_add,map_smul,Algebra.smul_def,map_add,map_mul,AlgHom.commutes,
      substPair_basis,substPair_basis]
    rfl
  have h : substPair a 1 (X : A[X]) (SymmetricAlgebra.ι A V (b true)) = X := by
    rw [g,substPair_basis]
    rfl
  change form (algebraMap A A[X]) 1 X y = _
  rw [← substPair_value,← e,write_val]
  change substPair a 1 X _ = _
  simp only [form,map_sum,map_mul,map_pow,AlgHom.commutes,l,h]
  rfl

theorem coefficient (b : Module.Basis Bool A V) (r : A) (i : Fin (m+1))
    {v y : Fin (m+1) → A} (e : write b m v = write (tilt b r) m y) :
    y i = (form C (1 + C (-r) * X) X v).coeff i.val := by
  rw [← form_eq b r e, coeff_of_form]
end TiltedJet
end

section
/-! Each coefficient varies polynomially over the coordinate algebra. -/
open Polynomial
variable {A : Type u} [CommRing A] {V : ModuleCat.{u} A}
  {m : ℕ} {I : Ideal A} {w : ℕ → ℕ}
namespace TiltedJet
open AffineParameters
variable {K : Type u} [Field K] [Algebra K A] {σ : Type}

/-- The coefficient of every changed row is a polynomial function of
the direction. No bound on the symmetric degree occurs here. -/
theorem polynomial_coefficient {r : (σ → K) → A} (hr : polynomial r)
    (v : Fin (m+1) → A) (i : ℕ) :
    polynomial (fun t => (form C (1 + C (-r t) * X) X v).coeff i) := by
  have z : polynomial fun t => C (-r t) :=
    hr.neg.map ((Algebra.linearMap A A[X]).restrictScalars K)
  have l : polynomial fun t => 1 + C (-r t) * X :=
    (polynomial.constant 1).add (z.mul (polynomial.constant X))
  have y : polynomial fun t => form C (1 + C (-r t) * X) X v := by
    unfold form
    exact polynomial.sum Finset.univ _ (fun j =>
      (polynomial.constant (C (v j))).mul
        ((polynomial.constant (X^j.val)).mul (l.pow (m-j.val))))
  exact y.map ((Polynomial.lcoeff A i).restrictScalars K)
end TiltedJet
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
