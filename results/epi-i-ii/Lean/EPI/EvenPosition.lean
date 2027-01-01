import EPI.EvenAllCorners

/-! Compute all four dimension functions in (9.1) from unrestricted
fixed-direction data. The same actual quartet centers realize all maxima. -/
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

def upperCount (X : Finset (Odd q)) := modified C q F X ∅

def lowerCount (Y : Finset (Odd q)) :=
  modified C q F ∅ Y + targetSize (K:=K) q U - (finrank K V + inserted q Y)

variable [CharZero K] [FiniteDimensional K V] [FiniteDimensional K U]

theorem even_restrictions :
    ∃ u : Arrangement q, k C (rebase q u) F = upperCount C q F ∅ ∧
      z C (rebase q u) F = lowerCount C q F ∅ ∧
      (∀ X : Finset (Odd q), kX C (rebase q u) F X = upperCount C q F X) ∧
      (∀ Y : Finset (Odd q), zY C (rebase q u) F Y = lowerCount C q F Y) := by
  obtain ⟨u,e⟩ := all_corners C q F
  have a (X : Finset (Odd q)) : kX C (rebase q u) F X = upperCount C q F X :=
    (strong_dimension C (rebase q u) F X).symm.trans (e X ∅)
  have l : k C (rebase q u) F = upperCount C q F ∅ :=
    (empty_strong C (rebase q u) F).symm.trans (a ∅)
  refine ⟨u,l,?_,a,fun Y => ?_⟩
  · rw [initial_index,l]
    have h : inserted q ∅ = 0 := by simp [inserted]
    rw [lowerCount,h,add_zero]
    rfl
  · exact (modified_index C (rebase q u) F Y).trans
      (congrArg (fun n => n + targetSize (K:=K) q U - (finrank K V + inserted q Y))
        (e ∅ Y))

end Cluster

end
end EPI.Quartet
