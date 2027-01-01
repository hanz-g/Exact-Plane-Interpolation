import EPI.SubstitutionInverse
import Mathlib.Algebra.Polynomial.Bivariate

/-! Bidegrees in the two rulings. The y-degree is measured after
swapping the two independent variables. -/
namespace EPI.Roster.Transform
open EPI.Sextic.Sample EPI.Roster.Rect Polynomial
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {H Q P : ℕ}

theorem swap_get (p : Plane K) (i j : ℕ) :
    ((Bivariate.swap p).coeff i).coeff j = (p.coeff j).coeff i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,coeff_add,hp,hq]
  | monomial n f =>
    induction f using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add,coeff_add,hp,hq]
    | monomial m c =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases h : m = i <;> by_cases k : n = j <;> simp [coeff_monomial,h,k]

theorem bidegree_iff (p : Plane K) :
    Bidegree H Q p ↔ p.natDegree ≤ Q ∧ (Bivariate.swap p).natDegree ≤ H := by
  unfold Bidegree
  apply and_congr_right
  intro _
  constructor
  · intro h
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    ext j
    rw [swap_get,coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (h j) hi),coeff_zero]
  rintro h j
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [← swap_get,coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h hi),coeff_zero]

theorem bidegree_sum {ι : Type*} {s : Finset ι} {f : ι → Plane K}
    (h : ∀ i ∈ s, Bidegree H Q (f i)) : Bidegree H Q (∑ i ∈ s, f i) := by
  rw [bidegree_iff,map_sum]
  exact ⟨natDegree_sum_le_of_forall_le _ _ fun i hi => (h i hi).1,
    natDegree_sum_le_of_forall_le _ _ fun i hi => ((bidegree_iff _).mp (h i hi)).2⟩

theorem bidegree_mul {p q : Plane K} {M : ℕ}
    (hp : Bidegree H Q p) (hq : Bidegree M P q) : Bidegree (H+M) (Q+P) (p*q) := by
  rw [bidegree_iff,map_mul]
  rw [bidegree_iff] at hp hq
  exact ⟨natDegree_mul_le.trans (Nat.add_le_add hp.1 hq.1),
    natDegree_mul_le.trans (Nat.add_le_add hp.2 hq.2)⟩

theorem bidegree_pow {p : Plane K} (h : Bidegree H Q p) (n : ℕ) :
    Bidegree (n*H) (n*Q) (p^n) := by
  rw [bidegree_iff,map_pow,natDegree_pow,natDegree_pow]
  rw [bidegree_iff] at h
  exact ⟨Nat.mul_le_mul_left _ h.1,Nat.mul_le_mul_left _ h.2⟩

theorem bidegree_zMap (p : K[X]) : Bidegree 0 p.natDegree (zMap K p) := by
  rw [bidegree_iff,zMap,coe_mapRingHom,natDegree_map,Bivariate.swap_map_C,natDegree_C]
  exact ⟨le_rfl,le_rfl⟩

theorem bidegree_divide {p q : Plane K} (d : K[X]) (nz : d ≠ 0)
    (h : p = zMap K d * q) (hp : Bidegree H (P+d.natDegree) p) :
    Bidegree H P q := by
  by_cases e : q = 0
  · simp [e,Bidegree]
  rw [h,bidegree_iff,map_mul,zMap,coe_mapRingHom,Bivariate.swap_map_C,
      natDegree_C_mul nz] at hp
  have hn : zMap K d ≠ 0 := (map_ne_zero_iff _ z_injective).mpr nz
  rw [zMap,coe_mapRingHom] at hn
  rw [natDegree_mul hn e,natDegree_map] at hp
  exact (bidegree_iff _).mpr ⟨by omega,hp.2⟩

variable [CharZero K] (a : Contact → K)

theorem bound_r₀ : Bidegree 1 20 (r₀ a (zMap K) 1 (C X)) := by
  rw [bidegree_iff,r₀,mul_one,map_sub,map_mul,zMap,coe_mapRingHom,Bivariate.swap_map_C,
    Bivariate.swap_map_C,Bivariate.swap_X]
  constructor
  · apply (natDegree_sub_le ..).trans
    rw [natDegree_map]
    exact max_le (degrees a).1 ((natDegree_mul_C_le ..).trans (by rw [natDegree_map];exact (degrees a).2.le))
  apply (natDegree_sub_le ..).trans
  exact max_le (by simp) ((natDegree_C_mul_le ..).trans_eq natDegree_X)

theorem bound_r₁ : Bidegree 1 20 (r₁ a (zMap K) 1 (C X)) := by
  rw [bidegree_iff,r₁,mul_one,map_sub,map_mul,map_mul,zMap,coe_mapRingHom,
    Bivariate.swap_map_C,Bivariate.swap_map_C,Bivariate.swap_map_C,Bivariate.swap_X]
  constructor
  · apply (natDegree_sub_le ..).trans
    apply max_le ((natDegree_mul_C_le ..).trans (by rw [natDegree_map];exact (degrees a).1))
    apply natDegree_mul_le.trans
    rw [natDegree_map,natDegree_map,natDegree_X]
    have e := (degrees a).2
    omega
  apply (natDegree_sub_le ..).trans
  exact max_le ((natDegree_C_mul_le ..).trans_eq natDegree_X) (by simp [← map_mul])

theorem backward_degree (v : Col H Q → K) :
    Bidegree H (Q + 20*H) (backward a v) := by
  apply bidegree_sum
  intro b _
  have h := bidegree_mul (bidegree_mul (bidegree_mul (bidegree_zMap (C (v b)))
    (bidegree_pow (bound_r₀ a) (H-b.1.val))) (bidegree_pow (bound_r₁ a) b.1.val))
    (bidegree_pow (bidegree_zMap (X : K[X])) b.2.val)
  rw [natDegree_C,natDegree_X] at h
  refine ⟨h.1.trans (by omega),fun i => (h.2 i).trans (by omega)⟩

end
end EPI.Roster.Transform
