import EPI.CapArrange

/-! Corollary 11.5 for the actual input label set. The grouping remains fixed on the output open neighborhood. -/

namespace EPI.Quartet.Asymptotic
open EPI.Quartet.Cluster EPI.Endpoint EPI.Matching BiranII
open Module LinearMap
noncomputable section
set_option autoImplicit false
open EPI.Quartet.Criteria EPI.Collision Filter Topology
open EPI.Quartet.Asymptotic
namespace Cap

variable {n : ℕ} {y : Fin n → ℝ}

theorem sorted_numerical (a : 37 ≤ n) (s : ∑ i, y i ^ 2 = 1)
    (c : Real.sqrt ((n:ℝ)-1) < ∑ i, y i) :
    let z := transform (y ∘ arrange y)
    (∀ i, 0 < y i) ∧ (∀ i, 0 < excess z i) ∧
      0 < kappa z ∧ kappa z + 2 < ∑ i, excess z i := by
  have h : Inside y := ⟨s,by simpa using c⟩
  have r : Fintype.card (Fin (n%4)) ≤ 3 := by simp;omega
  refine ⟨positive h,numerical (inside_rename _ h) (arranged y) r ?_⟩
  rw [Fintype.card_congr (arrange y),Fintype.card_fin]
  exact a

variable {K : Type*} [Field K] [CharZero K]

theorem exact_cap (a : 35 ≤ n) (s : ∑ i, y i ^ 2 = 1)
    (c : Real.sqrt ((n:ℝ)-1) < ∑ i, y i)
    (u : Fin (n%4) ⊕ Fin (n/4) → K × K) (f : Fin (n/4) → Cluster K)
    (hp : Function.Injective u)
    (w : Neighborhood u f (transform (y ∘ arrange y)))
    (L : Type*) [Field L] [CharZero L] :
    ∃ X, y ∈ X ∧ asymptoticCone L X := by
  have h : Inside y := ⟨s,by simpa using c⟩
  have r : Fintype.card (Fin (n%4)) ≤ 3 := by simp;omega
  have b : 35 ≤ Fintype.card (Grouping n) := by
    rw [Fintype.card_congr (arrange y),Fintype.card_fin]
    exact a
  obtain ⟨X,t,g⟩ := exact_near u f hp (inside_rename _ h) (arranged y) r b w L
  exact ⟨renamed (arrange y).symm X,t,rename_cone _ _ g⟩

end Cap

end
end EPI.Quartet.Asymptotic
