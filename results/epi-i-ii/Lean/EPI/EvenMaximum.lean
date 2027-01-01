import EPI.EvenAccepted

/-! An attained, nonnegative form of the maximum in (7.6). Using Nat
subtraction is harmless since the full subset has no penalty. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

open EPI.Leading EPI.Collision LinearMap SplitPencil
namespace Cluster
variable {V U I : Type*} [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
  (C : V →ₗ[K] U) (q : I → Cluster K) (F : I → ∀ j, V →ₗ[K] Layer K j)

variable [Fintype I] [DecidableEq I]

def corner : ℕ :=
  Finset.univ.sup fun J : Finset (Even q) =>
    finrank K (zerosOn (evenTrace C q F) J) - ∑ i ∈ Finset.univ \ J, price q i

theorem corner_value (n : ℕ) (h : bestCorner (outerCount (evenTrace C q F))
    (fun i => (price q i : ℤ)) Finset.univ ∅ (n : ℤ)) : corner C q F = n := by
  apply le_antisymm
  · apply Finset.sup_le
    intro J _
    have e := h.1 J (Finset.subset_univ _)
    rw [Finset.empty_union,outerCount,← Nat.cast_sum] at e
    omega
  · obtain ⟨J,_,e⟩ := h.2
    rw [Finset.empty_union,outerCount,← Nat.cast_sum] at e
    have a : n = finrank K (zerosOn (evenTrace C q F) J) -
        ∑ i ∈ Finset.univ \ J, price q i := by omega
    rw [a]
    exact Finset.le_sup (f:=fun L : Finset (Even q) =>
      finrank K (zerosOn (evenTrace C q F) L) - ∑ i ∈ Finset.univ \ L, price q i)
      (Finset.mem_univ J)

section
variable [CharZero K] {D : Type*} [Finite D]
  {A B : D → Type*} [∀ t, AddCommGroup (A t)] [∀ t, Module K (A t)]
  [∀ t, AddCommGroup (B t)] [∀ t, Module K (B t)] [∀ t, FiniteDimensional K (A t)]
  (H : ∀ t, A t →ₗ[K] B t) (G : ∀ t, I → ∀ j, A t →ₗ[K] Layer K j)

theorem simultaneous_maximum :
    ∃ u : Arrangement q, ∀ t,
      k (H t) (rebase q u) (G t) = corner (H t) q (G t) := by
  obtain ⟨u,e⟩ := SplitPencil.simultaneous (fun i : Even q => q i.val)
    (price q) (fun t => evenTrace (H t) q (G t))
  refine ⟨u,fun t => ?_⟩
  rw [actual_dim]
  exact (corner_value _ _ _ _ (e t)).symm

end
end Cluster

end
end EPI.Quartet
