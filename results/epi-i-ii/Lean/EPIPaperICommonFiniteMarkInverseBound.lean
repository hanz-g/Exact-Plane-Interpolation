import EPIPaperICommonFiniteMarkFourEquations
import EPIPaperICommonFiniteMarkFiveResidues

/-! Translate a potential inverse conjugate into a small relation at the actual nine nodes. -/

namespace EPI.Elliptic.FiniteMark
noncomputable section
set_option autoImplicit false
open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Marked
open EPI.Mixed Finset
open scoped Classical
variable {D : Coble.Div} {n : ℕ} {σ : Fin 9 → Fin 9}
  {a b c d : Fld} {z : ℝ} {e : ℤ}


section
/-! Pair the node factors in the actual left-to-right order, and center at the unique fixed node. -/
open Matrix
variable {m : Fin 9 → ℤ} {μ : ℝ} {r s t u v k : ℤ}

def marks (D : Coble.Div) (σ : Fin 9 → Fin 9) (i : Fin 9) := D.2 (σ i).succ

def exponent (D : Coble.Div) (σ : Fin 9 → Fin 9) (n : ℤ) :=
  2*(D.1+4*(numbers D).x-3*marks D σ 8-2*n)

def paired (m : Fin 9 → ℤ) :=
  (nodeWeight 7 * nodeWeight 6) ^ dev m 7 6 *
  (nodeWeight 2 * nodeWeight 1) ^ dev m 2 1 *
  (nodeWeight 0 * nodeWeight 3) ^ dev m 0 3 *
  (nodeWeight 5 * nodeWeight 4) ^ dev m 5 4

theorem unroll (f : Fin 9 → Fld) :
    ∏ i, f i = f 0*(f 1*(f 2*(f 3*(f 4*(f 5*(f 6*(f 7*f 8))))))) := by
  norm_num [Fin.prod_univ_succ]

theorem pairs (m : Fin 9 → ℤ) :
    ∏ i, nodeWeight i ^ (m i-m 8) * nodeWeight i ^ (m (flip i)-m 8) = paired m := by
  have q (i : Fin 9) : nodeWeight i ^ (m i-m 8) * nodeWeight i ^ (m (flip i)-m 8) =
      nodeWeight i ^ dev m i (flip i) := by
    rw [← zpow_add₀ (nodeWeight_ne i),dev]
    congr 1
    omega
  have t (i j : Fin 9) : dev m i j = dev m j i := by unfold dev;rw [add_comm]
  simp only [q,unroll,paired,mul_zpow]
  rw [show dev m 8 (flip 8) = 0 by change dev m 8 8 = 0;unfold dev;omega,zpow_zero,mul_one,
    show dev m 1 (flip 1) = dev m 2 1 from t 1 2,
    show dev m 3 (flip 3) = dev m 0 3 from t 3 0,
    show dev m 4 (flip 4) = dev m 5 4 from t 4 5,
    show dev m 6 (flip 6) = dev m 7 6 from t 6 7]
  ac_rfl

theorem norm_product (D : Coble.Div) (σ : Fin 9 → Fin 9) (n : ℤ) :
    scalar D n σ * scalar D n (σ ∘ flip) =
      EPI.Elliptic.w ^ exponent D σ n * paired (marks D σ) := by
  rw [scalar_formula D n (marks D σ 8),scalar_formula D n (marks D σ 8),
    mul_mul_mul_comm,← zpow_add₀ w_ne,← Finset.prod_mul_distrib,exponent,← two_mul]
  congr 1
  exact pairs (marks D σ)
end

section
/-! An inverse conjugate would give one scalar congruence on the bounded strip. -/
open Matrix
variable {m : Fin 9 → ℤ} {μ : ℝ} {r s t u v k : ℤ}

theorem read_pairs (m : Fin 9 → ℤ) : Reading (paired m)
    (linear m 1057456346468905999818 1334515303020995388674 1083406153992332640568 1237814622688579645982) :=
  (((read76.pow _).mul (read21.pow _)).mul (read03.pow _)).mul (read54.pow _)

theorem inverse_forces {k : ℤ}
    (p : square D σ k = (square D (σ ∘ flip) k)⁻¹) :
    residue (marks D σ) (exponent D σ k) := by
  have u : (scalar D k σ * scalar D k (σ ∘ flip))^2 = 1 := by
    rw [mul_pow]
    unfold square at p
    rw [p,inv_mul_cancel₀ (pow_ne_zero 2 (reflected_period D k σ).ne.2)]
  rw [norm_product] at u
  exact ((readw.pow _).mul (read_pairs _)).kill u

end

end
end EPI.Elliptic.FiniteMark
