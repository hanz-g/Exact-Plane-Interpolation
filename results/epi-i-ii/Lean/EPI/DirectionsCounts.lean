import EPI.DirectionsAttained

/-! Both forms of the odd test in terms of fixed-direction dimensions.
All parameters of the realizing pencils have been eliminated. -/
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

variable [DecidableEq I] (A B : Finset (Odd q))

variable [Fintype I]

def kFixed := maximum C q F ∅ ∅
def zFixed := loss C q F ∅

def FixedCounts (x : Odd q → ℕ) : Prop :=
  x ≤ capacity q ∧ ∑ i, x i = min (kFixed C q F) (zFixed C q F) ∧
    (∀ X : Finset (Odd q), ∑ i ∈ X, x i ≤ kFixed C q F - maximum C q F X ∅) ∧
    (∀ Y : Finset (Odd q), ∑ i ∈ Y, x i ≤ zFixed C q F - loss C q F Y)

variable [CharZero K] [FiniteDimensional K V] [FiniteDimensional K U]

theorem realizes :
    ∃ u : Arrangement q, k C (rebase q u) F = kFixed C q F ∧
      z C (rebase q u) F = zFixed C q F ∧
      (∀ X : Finset (Odd q), kX C (rebase q u) F X = maximum C q F X ∅) ∧
      (∀ Y : Finset (Odd q), zY C (rebase q u) F Y = loss C q F Y) := by
  obtain ⟨u,l,m,a,b⟩ := even_restrictions C q F
  exact ⟨u,l.trans (maximum_eq ..).symm,m.trans (loss_eq ..).symm,
    fun X => (a X).trans (maximum_eq ..).symm,fun Y => (b Y).trans (loss_eq ..).symm⟩

theorem fixed_counts : FixedTest C q F ↔ ∃ x, FixedCounts C q F x := by
  obtain ⟨u,l,m,a,b⟩ := realizes C q F
  have test : FixedTest C q F ↔ OddTest C (rebase q u) F := by
    unfold FixedTest OddTest
    refine forall_congr' fun X => forall_congr' fun Y => forall_congr' fun _ => ?_
    rw [a X,b Y,l,m]
    rfl
  rw [test,odd_counts]
  refine exists_congr fun x => ?_
  unfold Counts FixedCounts
  rw [l,m]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr ?_ ?_
  · refine forall_congr' fun X => ?_
    rw [a X]
    rfl
  · refine forall_congr' fun Y => ?_
    rw [b Y]
    rfl

theorem fixed_bounds :
    maximum C q F A ∅ ≤ kFixed C q F ∧ loss C q F B ≤ zFixed C q F := by
  obtain ⟨u,l,m,a,b⟩ := realizes C q F
  rw [← a A,← b B,← l,← m]
  refine ⟨Submodule.finrank_le _,?_⟩
  have h := relax_dimension (T C (rebase q u) F 0) (insertionSpace (insertion (rebase q u) U) B)
  unfold zY z relaxed
  omega

theorem fixed_index :
    kFixed C q F + targetSize (K:=K) q U = finrank K V + zFixed C q F := by
  obtain ⟨u,l,m,_⟩ := realizes C q F
  rw [← l,← m]
  exact dimension C (rebase q u) F

end Cluster

end
end EPI.Quartet
