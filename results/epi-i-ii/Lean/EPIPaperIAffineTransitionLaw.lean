import EPIPaperIWeightedTransition
import Mathlib.Algebra.Polynomial.Coeff

/-! The weighted transition matrices compose in affine order. The proof
works over arbitrary commutative rings, including residue rings of
nonreduced bases. No division by binomial coefficients is used. -/
namespace EPI.Incidence.Coble.TwoWeights
open EPIPaperI.ActualInitialWeightIdeals
noncomputable section
set_option autoImplicit false
variable {A B : Type*} [CommRing A] [CommRing B]
variable {x y t d g : A} {p q w u a b : ℕ} {ρ : A →+* B}

variable {m : ℕ}

def valueAt {R : Type*} [CommRing R] (φ : A →+* R) (v : Fin (m+1) → A) (s : R) : R :=
  ∑ i, φ (v i) * s^i.val

theorem affine_value {R : Type*} [CommRing R] (φ : A →+* R) (c z : A) (s : R) :
    ∀ v : Fin (m+1) → A, valueAt φ (shift c z v) s =
      valueAt φ v (φ c * s + φ z) := by
  have h : ∀ v : Fin (m/1+1) → A,
      (∑ i, φ (shift c z v i) * s^i.val) =
      ∑ i, φ (v i) * (φ c * s + φ z)^i.val := by
    intro v
    have l := weighted_change s 1 (φ c) (φ z) (Nat.zero_lt_succ 0) m (φ ∘ v)
    simp only [weightedSum,LinearMap.coe_mk,AddHom.coe_mk,one_pow,mul_one,one_mul,
      Function.comp_apply] at l
    simp_rw [map_shift]
    exact l.symm
  rw [Nat.div_one m] at h
  exact h

theorem valueAt_injective :
    Function.Injective (fun v : Fin (m+1) → A => valueAt Polynomial.C v Polynomial.X) := by
  have coeff (v : Fin (m+1) → A) (i : Fin (m+1)) :
      (valueAt Polynomial.C v Polynomial.X).coeff i.val = v i := by
    simp only [valueAt,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul_X_pow,
      Fin.val_inj,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  intro u v h
  funext i
  exact (coeff u i).symm.trans ((congrArg (fun f : Polynomial A => f.coeff i.val) h).trans
    (coeff v i))

theorem shift_comp (c z c' z' : A) (v : Fin (m+1) → A) :
    shift c z (shift c' z' v) = shift (c'*c) (c'*z+z') v := by
  apply valueAt_injective
  simp only [affine_value,map_mul,map_add]
  congr 1
  ring

theorem shift_id (v : Fin (m+1) → A) : shift 1 0 v = v := by
  apply valueAt_injective
  simp only [affine_value,map_one,map_zero,one_mul,add_zero]

end
end EPI.Incidence.Coble.TwoWeights
