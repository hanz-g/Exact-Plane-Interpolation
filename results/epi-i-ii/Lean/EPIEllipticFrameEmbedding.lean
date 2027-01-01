import EPIEllipticFrameInvariance

/-! The entire truncated Taylor frame is faithful, by applying the same criterion to rectangular jets of arbitrary height. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

open PowerSeries
variable {K : Type*} [Field K] {n i j t k : ℕ} {m : ℕ → ℤ}

variable {g v : PowerSeries (PowerSeries K)}

variable {x : Fin (n+1) → PowerSeries K}

def fromTop (x : Fin (n+1) → PowerSeries K) (j : ℕ) := x ⟨n-j,by omega⟩

def pullFrame (n : ℕ) (v g : PowerSeries (PowerSeries K)) :
    (Fin (n+1) → PowerSeries K) →ₗ[K] (Fin (n+1) → PowerSeries K) where
  toFun x i := combineRows n (chartEntry v g) (fromTop x) i
  map_add' x y := by funext i; simp only [combineRows,fromTop,Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' a x := by
    funext i
    simp only [combineRows,fromTop,Pi.smul_apply,smul_sum,mul_smul_comm,RingHom.id_apply]

theorem pullFrame_coeff (v g : PowerSeries (PowerSeries K)) (x : Fin (n+1) → PowerSeries K)
    (i : Fin (n+1)) :
    pullFrame n v g x i = coeff i (evaluateFrame v g n (fromTop x)) :=
  (congrFun (chart_formula v g n (fromTop x)) i).symm

theorem LocalChange.injective (h : LocalChange v g) (n : ℕ) :
    Function.Injective (pullFrame n v g) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x e
  funext j
  apply PowerSeries.ext
  intro k
  have s : Stair n (fun _ => (k:ℤ)+1) := by intro i _ i' _; dsimp; omega
  have t : FlatJet n (fun _ => (k:ℤ)+1)
      (combineRows n (chartEntry v g) (fromTop x)) := by
    intro i a r _
    have u : combineRows n (chartEntry v g) (fromTop x) i = 0 :=
      congrFun e ⟨i,by omega⟩
    rw [u,map_zero]
  have r := ((h.frame n).invariant s).mp t (n-j.val) (by omega) k (by dsimp; omega)
  unfold fromTop at r
  have y : (⟨n-(n-j.val),by omega⟩ : Fin (n+1)) = j := Fin.ext (by simp; omega)
  rw [y] at r
  rw [Pi.zero_apply,map_zero,r]

end
end EPI.Elliptic
