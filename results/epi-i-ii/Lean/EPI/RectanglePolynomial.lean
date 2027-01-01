import EPI.WeightedGraph

/-! Bidegree coordinates, with z as the outer polynomial variable.
The graph rows are exactly the Taylor coefficients after z ↦ z + X². -/
namespace EPI.Roster.Rect
open EPI.Sextic.Sample Polynomial
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {H Q U : ℕ}

abbrev Plane (K : Type*) [Field K] := Polynomial K[X]

def encode (v : Col H Q → K) : Plane K :=
  ∑ b, monomial b.2.val (monomial b.1.val (v b))

def read (H Q : ℕ) (f : Plane K) (b : Col H Q) : K := (f.coeff b.2.val).coeff b.1.val

def Bidegree (H Q : ℕ) (f : Plane K) : Prop :=
  f.natDegree ≤ Q ∧ ∀ j, (f.coeff j).natDegree ≤ H

theorem encode_get (v : Col H Q → K) (i j : ℕ) :
    ((encode v).coeff j).coeff i =
      ∑ b, if b.1.val = i ∧ b.2.val = j then v b else 0 := by
  rw [encode,finsetSum_coeff,finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro b _
  by_cases e : b.2.val = j <;> simp [coeff_monomial,Finsupp.single_apply,e]

theorem read_encode (v : Col H Q → K) : read H Q (encode v) = v := by
  funext b
  rw [read,encode_get,Finset.sum_eq_single b]
  · simp
  · intro c _ h
    rw [ite_eq_right]
    exact fun e => h (Prod.ext (Fin.ext e.1) (Fin.ext e.2))
  · simp

theorem encode_injective : Function.Injective (encode (K := K) (H := H) (Q := Q)) :=
  Function.LeftInverse.injective (read_encode (K := K) (H := H) (Q := Q))

theorem encode_bounded (v : Col H Q → K) : Bidegree H Q (encode v) := by
  constructor
  · refine natDegree_sum_le_of_forall_le _ _ fun b _ => (natDegree_monomial_le _).trans ?_
    omega
  intro j
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [encode_get]
  exact Finset.sum_eq_zero fun b _ => ite_eq_right (by omega)

theorem encode_read {f : Plane K} (h : Bidegree H Q f) : encode (read H Q f) = f := by
  ext j i
  by_cases hj : Q < j
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (encode_bounded _).1 hj),
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h.1 hj)]
  by_cases hi : H < i
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ((encode_bounded _).2 j) hi),
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (h.2 j) hi)]
  exact congrFun (read_encode (read H Q f))
    ((⟨i,by omega⟩ : Fin (H+1)),(⟨j,by omega⟩ : Fin (Q+1)))

theorem taylor_encode (v : Col H Q → K) (r : ℕ) :
    (taylor (X^2) (encode v)).coeff r = graph v r := by
  rw [taylor_coeff,encode,map_sum,eval_finsetSum,graph]
  apply Finset.sum_congr rfl
  intro b _
  rw [hasseDeriv_monomial,eval_monomial,← C_eq_natCast,C_mul_monomial,← pow_mul,
    monomial_mul_X_pow]

theorem graph_injective :
    Function.Injective (graph (K := K) (H := H) (Q := Q)) := by
  intro v w h
  apply encode_injective
  apply taylor_injective (X^2)
  ext r
  rw [taylor_encode,taylor_encode,h]

def encodeLinear (K : Type*) [Field K] (H Q : ℕ) : (Col H Q → K) →ₗ[K] Plane K where
  toFun := encode
  map_add' v w := by simp only [encode,Pi.add_apply,map_add,Finset.sum_add_distrib]
  map_smul' a v := by
    simp only [encode,Pi.smul_apply,RingHom.id_apply,Finset.smul_sum,smul_monomial]

end
end EPI.Roster.Rect
