import EPI.RectanglePolynomial

/-! The domain in (13.2) and the expansion at z-X². The coefficient
bound follows from the bidegree after removing the monic factors. -/
namespace EPI.Roster.Rect
open EPI.Sextic.Sample Polynomial
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {H Q U W : ℕ} {A : Contact → K}

abbrev Pieces (K : Type*) [Field K] (Q : ℕ) := Fin (Q+1) → K[X]

def assemble (A : Contact → K) (U : ℕ) (w : Pieces K Q) : Plane K :=
  ∑ j : Fin (Q+1), C (reflected A ^ (U - 2*j.val) * w j) * (X - C (X^2))^j.val

def assembleLinear (A : Contact → K) (Q U : ℕ) : Pieces K Q →ₗ[K] Plane K where
  toFun := assemble A U
  map_add' v w := by
    simp only [assemble,Pi.add_apply,mul_add,map_add,add_mul,Finset.sum_add_distrib]
  map_smul' a v := by
    simp only [assemble,Pi.smul_apply,RingHom.id_apply,Finset.smul_sum,
      ← smul_C,mul_smul_comm,smul_mul_assoc]

theorem translate_assemble (A : Contact → K) (U : ℕ) (w : Pieces K Q) :
    taylor (X^2) (assemble A U w) =
    ∑ j : Fin (Q+1), monomial j.val (reflected A ^ (U - 2*j.val) * w j) := by
  rw [assemble,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [taylor_apply,mul_comp,C_comp,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right,
    C_mul_X_pow_eq_monomial]

theorem assemble_get (A : Contact → K) (U : ℕ) (w : Pieces K Q) (j : Fin (Q+1)) :
    (taylor (X^2) (assemble A U w)).coeff j.val =
      reflected A ^ (U - 2*j.val) * w j := by
  rw [translate_assemble,finsetSum_coeff,Finset.sum_eq_single j]
  · simp
  · intro i _ h
    simp [coeff_monomial,Fin.val_ne_of_ne h]
  · simp

theorem assemble_degree (A : Contact → K) (U : ℕ) (w : Pieces K Q) :
    (assemble A U w).natDegree ≤ Q := by
  rw [← natDegree_taylor _ (X^2),translate_assemble]
  refine natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_monomial_le _).trans ?_
  omega

theorem assemble_injective (A : Contact → K) (U Q : ℕ) :
    Function.Injective (assemble (Q := Q) A U) := by
  intro w w' h
  funext j
  apply mul_left_cancel₀ (reflected_ne A (U-2*j.val))
  rw [← assemble_get,← assemble_get,h]

theorem assemble_iff (v : Col H Q → K) (w : Pieces K Q) :
    assemble A U w = encode v ↔
      ∀ j : Fin (Q+1), graph v j.val = reflected A ^ (U - 2*j.val) * w j := by
  constructor
  · intro h j
    rw [← taylor_encode,← h,assemble_get]
  intro h
  apply taylor_injective (X^2)
  ext1
  apply Finsupp.ext
  intro r
  by_cases hr : r < Q+1
  · exact (assemble_get A U w ⟨r,hr⟩).trans ((h ⟨r,hr⟩).symm.trans (taylor_encode v r).symm)
  rw [taylor_encode,graph_out v (by omega)]
  apply coeff_eq_zero_of_natDegree_lt
  rw [natDegree_taylor]
  exact lt_of_le_of_lt (assemble_degree A U w) (by omega)

theorem weighted_assemble (A : Contact → K) (U : ℕ) (v : Col H Q → K) :
    Weighted A v U ↔ ∃ w : Pieces K Q, assemble A U w = encode v := by
  constructor
  · intro h
    choose w hw using h
    exact ⟨fun j => w j.val,(assemble_iff _ _).mpr (fun j => hw j.val)⟩
  rintro ⟨w,hw⟩ r
  by_cases hr : r < Q+1
  · exact ⟨w ⟨r,hr⟩,(assemble_iff _ _).mp hw ⟨r,hr⟩⟩
  rw [graph_out v (by omega)]
  exact dvd_zero _

def PieceBounds (H W : ℕ) (w : Pieces K Q) : Prop :=
  ∀ j, (w j).natDegree ≤ min (6*W + 38*j.val) (H + 2*(Q-j.val))

theorem piece_bounds (v : Col H Q → K) (w : Pieces K Q)
    (he : assemble A U w = encode v) (p : H + 2*Q ≤ 20*U + 6*W) :
    PieceBounds H W w := by
  intro j
  by_cases hz : w j = 0
  · simp [hz]
  have d := graph_bound v j.val
  rw [(assemble_iff _ _).mp he j,natDegree_mul (reflected_ne _ _) hz,reflected_degree] at d
  omega

end
end EPI.Roster.Rect
