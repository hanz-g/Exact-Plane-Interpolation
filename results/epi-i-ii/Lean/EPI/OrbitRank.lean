import EPI.MarkedMinor
import Mathlib.LinearAlgebra.Vandermonde

/-! Rank lower bounds assembled from the character blocks of a cyclic
orbit. The rows in each small test may be selected independently. -/
namespace EPI.Orbit
open Matrix LinearMap Module
noncomputable section
set_option autoImplicit false
variable {K α ρ σ : Type*} [Field K] {l : ℕ} (A : Matrix ρ α K)

def Block (w : α → ℕ) (l k n : ℕ) : Prop :=
  ∃ c : Fin n → α, (∀ j, w (c j) % l = k) ∧
    n ≤ (A.submatrix _root_.id c).rank

theorem independent {n : ℕ} {A : Matrix ρ (Fin n) K} (h : n ≤ A.rank)
    (v : Fin n → K) (hv : A *ᵥ v = 0) : v = 0 := by
  have he := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin,finrank_pi,Fintype.card_fin] at he
  have h0 : ker A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  exact (ker_eq_bot.mp h0) (show A.mulVecLin v = A.mulVecLin 0 from hv.trans (map_zero _).symm)

theorem pow_mod {x : K} (h : x^l = 1) (i : ℕ) : x^i = x^(i%l) := by
  calc
    x^i = x^(i%l + l*(i/l)) := congrArg (x^·) (Nat.mod_add_div i l).symm
    _ = _ := by rw [pow_add,pow_mul,h,one_pow,mul_one]

theorem assemble [Finite α] (B : Matrix σ α K)
    (w : α → ℕ) (z : Fin l → K) (hz : Function.Injective z)
    (hp : ∀ j, z j ^ l = 1)
    (e : Fin l → ρ → σ) (r : Fin l → ρ → K)
    (h : ∀ j i a, r j i * B (e j i) a = z j ^ w a * A i a)
    (n : Fin l → ℕ) (hb : ∀ k, Block A w l k.val (n k)) :
    ∑ k, n k ≤ B.rank := by
  choose c hc hr using hb
  let cs := fun b : (Σ k, Fin (n k)) => c b.1 b.2
  let M := B.submatrix _root_.id cs
  have inj : Function.Injective M.mulVecLin := by
    apply ker_eq_bot.mp
    apply ker_eq_bot'.mpr
    intro v hv
    have eq (i : ρ) : (fun k => (A.submatrix _root_.id (c k) *ᵥ
        (fun t => v ⟨k,t⟩)) i) = 0 := by
      refine Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero hz fun j => ?_
      have he := congrFun (show M *ᵥ v = 0 from hv) (e j i)
      calc
        _ = r j i * (M *ᵥ v) (e j i) := by
          rw [Matrix.mulVec_apply_eq_sum,Fintype.sum_sigma,Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Matrix.mulVec_apply_eq_sum,Finset.mul_sum,Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          change z j ^ k.val * (A i (c k t) * v ⟨k,t⟩) =
            r j i * (B (e j i) (c k t) * v ⟨k,t⟩)
          rw [← mul_assoc,← mul_assoc,h,pow_mod (hp j) (w _),hc]
        _ = 0 := by rw [he];exact mul_zero _
    funext ⟨k,t⟩
    have e0 : A.submatrix _root_.id (c k) *ᵥ (fun t => v ⟨k,t⟩) = 0 :=
      funext fun i => congrFun (eq i) k
    exact congrFun (independent (hr k) _ e0) t
  have hM := finrank_range_of_inj inj
  rw [Matrix.finrank_range_mulVecLin,finrank_pi,Fintype.card_sigma] at hM
  simp only [Fintype.card_fin] at hM
  exact hM.ge.trans (rank_submatrix_le B _ _)

end
end EPI.Orbit
