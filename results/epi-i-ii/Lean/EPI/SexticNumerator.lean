import EPI.RestrictionIndependent
import EPI.RuledSystem

/-! An undivided bivariate polynomial of bidegree (6d+2q,q).
The degree bound uses the cancellation in P − y²B. -/
namespace EPI.Roster.Direct
open EPI.Sextic.Sample EPI.Roster.Rect EPI.Roster.Transform Polynomial
noncomputable section
set_option autoImplicit false
variable {d : ℕ} {K : Type*} [Field K]

def L (K : Type*) [Field K] : Plane K := X-C (X^2)

theorem C_bound {p : K[X]} {n : ℕ} (h : p.natDegree ≤ n) :
    Bidegree n 0 (C p) := by
  rw [bidegree_iff,Bivariate.swap_C,natDegree_map,natDegree_C]
  exact ⟨le_rfl,h⟩

theorem larger {m n r s : ℕ} {f : Plane K}
    (h : Bidegree m n f) (hr : m ≤ r) (hs : n ≤ s) : Bidegree r s f :=
  ⟨h.1.trans hs,fun j => (h.2 j).trans hr⟩

theorem linear_bound {p u : K[X]} {n : ℕ} (hp : p.natDegree ≤ n)
    (hu : u.natDegree ≤ n) : Bidegree n 1 (line p u) := by
  rw [bidegree_iff,line,map_add,map_mul,Bivariate.swap_C,Bivariate.swap_C,Bivariate.swap_Y]
  constructor
  · refine (natDegree_add_le ..).trans (max_le ?_ ?_)
    · simp
    exact (natDegree_mul_C_le ..).trans_eq natDegree_X
  exact (natDegree_add_le ..).trans (max_le ((natDegree_map _).trans_le hp)
    ((natDegree_C_mul_le ..).trans ((natDegree_map _).trans_le hu)))

theorem L_bound : Bidegree 2 1 (L K) := by
  rw [bidegree_iff,L,map_sub,Bivariate.swap_Y,Bivariate.swap_C]
  constructor
  · exact (natDegree_sub_le ..).trans (by simp)
  exact (natDegree_sub_le ..).trans (by rw [natDegree_C,natDegree_map,natDegree_X_pow];decide)

variable [CharZero K] [IsAlgClosed K]

def E (c : K) := C (product (param c)) * (C (product (param c)) + C (B c) * L K)

theorem E_bound (c : K) : Bidegree 38 1 (E c) := by
  have h : E c = C (product (param c)) *
      line (product (param c) - B c * X^2) (B c) := by
    rw [E,L,line,map_sub,map_mul]
    ring
  rw [h]
  exact bidegree_mul (C_bound (product_degree _).le)
    (linear_bound ((B_degree c).2.trans (by decide)) (B_degree c).1)

def form (c : K) (a : BasisIndex d) :=
  C (tr c a) * L K ^ (d/6-power a) * E c ^ power a

def numerator (c : K) (d : ℕ) : (BasisIndex d → K) →ₗ[K] Plane K where
  toFun v := ∑ a, C (C (v a)) * form c a
  map_add' v w := by simp only [Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]
  map_smul' u v := by
    simp only [Pi.smul_apply,smul_eq_mul,map_mul,RingHom.id_apply,plane_smul,mul_assoc,
      Finset.mul_sum]

theorem num_eq (c : K) (v : BasisIndex d → K) :
    numerator c d v = ∑ a, C (C (v a)) * form c a := rfl

theorem num_bound (c : K) (v : BasisIndex d → K) :
    Bidegree (6*d+2*(d/6)) (d/6) (numerator c d v) := by
  rw [num_eq]
  apply bidegree_sum
  intro a _
  have g := tr_bound c a
  have p := power_le a
  apply larger (bidegree_mul (C_bound (natDegree_C (a := v a)).le)
    (bidegree_mul (bidegree_mul (C_bound (le_refl (tr c a).natDegree))
      (bidegree_pow L_bound (d/6-power a))) (bidegree_pow (E_bound c) (power a)))) <;> omega

end
end EPI.Roster.Direct
