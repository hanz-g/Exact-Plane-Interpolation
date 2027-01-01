import EPI.MomentDimension
import EPI.MomentReflection

/-! Return to ordinary Taylor rows binom(i,k). Decreasing jet lengths make the two kernel constraints equivalent, in particular at k=0. -/

namespace EPI.Moment.Line
noncomputable section
set_option autoImplicit false
open Finset

open Module LinearMap Polynomial

variable {K : Type*} [Field K] {a i j k : ℕ} {e : ℤ} {L R : ℕ → ℤ}
    {q : ℕ → ℕ} {D : ℕ → K[X]}

def oriented (a : ℕ) (e : ℤ) (L R : ℕ → ℤ) (D : ℕ → K[X]) (q s : ℕ → ℕ) :
    Source K a e L R →ₗ[K] Target K a q :=
  LinearMap.pi fun k : Fin a => LinearMap.pi fun d : Fin (q k.val) =>
    ∑ i ∈ range a, ((s i).choose k.val:K) • ((lcoeff K d.val).comp (column a e L R D i))

abbrev taylorJets (a : ℕ) (e : ℤ) (L R : ℕ → ℤ) (D : ℕ → K[X]) (q : ℕ → ℕ) :=
  oriented a e L R D q id

def Nested (a : ℕ) (q : ℕ → ℕ) := ∀ ⦃i k⦄, i ≤ k → k < a → q k ≤ q i

theorem oriented_apply (x : Source K a e L R) (s : ℕ → ℕ) (k : Fin a) (d : Fin (q k.val)) :
    oriented a e L R D q s x k d =
      functional a s (fun i => (column a e L R D i x).coeff d.val) k.val := by
  simp only [oriented,LinearMap.pi_apply,LinearMap.sum_apply,LinearMap.smul_apply,comp_apply,
    lcoeff_apply,smul_eq_mul,functional]

theorem backwards (a : ℕ) (e : ℤ) (L R : ℕ → ℤ) (D : ℕ → K[X]) (q : ℕ → ℕ) :
    oriented a e L R D q (fun i => a-1-i) = jets a e L R D q := by
  apply LinearMap.ext
  intro x
  funext k d
  rw [oriented_apply]
  exact (row_coefficient (D:=D) (k:=k.val) x d.val).symm

variable [CharZero K]

theorem reverse_kernel (w : Nested a q) {s t : ℕ → ℕ}
    (g : ∀ i, i < a → s i+t i = a-1) :
    ker (oriented a e L R D q s) ≤ ker (oriented a e L R D q t) := by
  intro x v
  rw [mem_ker] at v ⊢
  funext k d
  rw [oriented_apply]
  apply EPI.Moment.reflect _ g
  intro j y
  have b : j < a := lt_of_le_of_lt y k.isLt
  have u : d.val < q j := lt_of_lt_of_le d.isLt (w y k.isLt)
  have c := congrFun (congrFun v (⟨j,b⟩ : Fin a)) (⟨d.val,u⟩ : Fin (q j))
  rw [oriented_apply] at c
  exact c

theorem taylor_kernel (w : Nested a q) :
    ker (taylorJets a e L R D q) = ker (jets a e L R D q) := by
  rw [← backwards]
  exact le_antisymm (reverse_kernel w (fun i b => by dsimp;omega))
    (reverse_kernel w (fun i b => by dsimp;omega))

end
end EPI.Moment.Line
