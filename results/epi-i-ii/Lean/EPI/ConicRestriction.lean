import EPI.ConicTrace

/-! At the degree equal to the sum of endpoint orders the entire
restriction is determined by its leading coefficient and both endpoints. -/
namespace EPI.Quartet.Conic
open EPIOneMarkedRees EPI.PolynomialJet EPI.PlaneLine BiranII
open Polynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K} {p q u v : R K}
open EPI.Leading


open Filter EPI.Polar EPI.Matching
variable {r : K}

variable {x y z : K}

variable {s : K} {j : ℕ}

variable {v : Diagram}

variable {o : Cluster K} {e : ℕ}

variable {h k : K} {n : ℕ}
namespace Trace

theorem top_eq (s x h : K) (a : f.totalDegree ≤ m) :
    (trace s x h f).coeff m = (trace s x h (top m f)).coeff m := by
  have t : (top m f).totalDegree ≤ m := (MvPolynomial.homogeneousComponent_isHomogeneous _ _).totalDegree_le
  have g : (f-top m f).totalDegree ≤ m :=
    (MvPolynomial.totalDegree_sub ..).trans (max_le a t)
  have e : top m (f-top m f) = 0 := by
    rw [map_sub,top,MvPolynomial.homogeneousComponent_eq_self
      (MvPolynomial.homogeneousComponent_isHomogeneous _ _),sub_self]
  apply sub_eq_zero.mp
  rw [← coeff_sub,← map_sub]
  rcases (vanish g).mp e with u|u
  · rw [u,map_zero,coeff_zero]
  · exact coeff_eq_zero_of_natDegree_lt ((bound _ _ le_rfl).trans_lt u)

def pair (a b : K) (m n : ℕ) : K[X] := (X-C a)^m*(X-C b)^n

theorem pair_monic (a b : K) (m n : ℕ) : (pair a b m n).Monic :=
  ((monic_X_sub_C _).pow m).mul ((monic_X_sub_C _).pow n)

theorem pair_degree (a b : K) (m n : ℕ) : (pair a b m n).natDegree = m+n := by
  rw [pair,natDegree_mul ((monic_X_sub_C _).pow _).ne_zero ((monic_X_sub_C _).pow _).ne_zero,
    natDegree_pow,natDegree_pow,natDegree_X_sub_C,natDegree_X_sub_C,mul_one,mul_one]

theorem saturate {r : K[X]} (a : r.natDegree ≤ m+n) (b : pair x y m n ∣ r) :
    r = pair x y m n * C (r.coeff (m+n)) := by
  obtain ⟨v,rfl⟩ := b
  by_cases z : v = 0
  · simp [z]
  rw [natDegree_mul (pair_monic _ _ _ _).ne_zero z,pair_degree] at a
  have e := eq_C_of_natDegree_eq_zero (show v.natDegree=0 by omega)
  have u := (pair_monic x y m n).coeff_natDegree
  rw [pair_degree] at u
  rw [e,coeff_mul_C,u,one_mul]

end Trace

end
end EPI.Quartet.Conic
