import EPI.CapCorollary
import Mathlib.Data.Fin.Tuple.Sort
import BiranIIRenameCone

/-! Sort all n coordinates, take consecutive blocks, and leave exactly the last n mod 4 labels. -/

namespace EPI.Quartet.Asymptotic
open EPI.Quartet.Cluster EPI.Endpoint EPI.Matching BiranII
open Module LinearMap
noncomputable section
set_option autoImplicit false
open EPI.Quartet.Criteria EPI.Collision Filter Topology
open EPI.Quartet.Asymptotic
namespace Cap

abbrev Grouping (n : ℕ) := Labels (Fin (n%4)) (Fin (n/4))

def index (n : ℕ) : Grouping n ≃ Fin n :=
  (Equiv.sumComm ..).trans ((Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans
    (finSumFinEquiv.trans (finCongr (by omega))))

theorem pos (n : ℕ) (i : Fin (n/4)) (k : Fin 4) :
    (index n (.inr (i,k))).val = k.val + 4*i.val := by
  simp [index,finProdFinEquiv_apply_val]

theorem last (n : ℕ) (j : Fin (n%4)) :
    (index n (.inl j)).val = n/4*4 + j.val := by simp [index]

theorem sorted {n : ℕ} {y : Fin n → ℝ} (h : Antitone y) :
    Sorted (y ∘ index n) := by
  refine ⟨fun i j k t => h ?_,fun i j t => h ?_,fun i j => h ?_⟩
  · rw [Fin.le_def,pos,pos]; omega
  · rw [Fin.le_def,pos,pos]; simp; omega
  · rw [Fin.le_def,pos,last]; simp; omega

def arrange {n : ℕ} (y : Fin n → ℝ) : Grouping n ≃ Fin n :=
  (index n).trans (Tuple.sort (fun i => OrderDual.toDual (y i)))

theorem arranged {n : ℕ} (y : Fin n → ℝ) : Sorted (y ∘ arrange y) := by
  have a : Antitone (y ∘ Tuple.sort (fun i => OrderDual.toDual (y i))) :=
    fun _ _ t => Tuple.monotone_sort (fun i => OrderDual.toDual (y i)) t
  exact sorted a

theorem inside_rename {D D' : Type*} [Fintype D] [Fintype D'] (e : D' ≃ D)
    {y : D → ℝ} (h : Inside y) : Inside (y ∘ e) := by
  refine ⟨(Equiv.sum_comp e (fun i => y i^2)).trans h.sphere,?_⟩
  rw [Fintype.card_congr e]
  exact h.high.trans_eq (Equiv.sum_comp e y).symm

end Cap

end
end EPI.Quartet.Asymptotic
