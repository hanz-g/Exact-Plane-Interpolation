import EPI.DirectionsIso

/-! Formula (7.6) as an explicit maximum of dimensions of unaugmented
section spaces. It contains no pencil or existential choice of extra columns. -/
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

def maximum (A B : Finset (Odd q)) : ℕ :=
  Finset.univ.sup fun J : Finset (Even q) =>
    finrank K (directionSpace C q F A B J) - ∑ i ∈ Finset.univ \ J, price q i

theorem maximum_eq (A B : Finset (Odd q)) :
    maximum C q F A B = modified C q F A B := by
  unfold maximum modified corner
  apply Finset.sup_congr rfl
  intro J _
  exact congrArg (fun a => a - ∑ i ∈ Finset.univ \ J, price q i)
    (projected_dimension C q F A B J).symm

def loss (B : Finset (Odd q)) :=
  maximum C q F ∅ B + targetSize (K:=K) q U - (finrank K V + inserted q B)

theorem loss_eq (B : Finset (Odd q)) : loss C q F B = lowerCount C q F B := by
  rw [loss,maximum_eq]
  rfl

open EPI.Matching

def FixedTest : Prop :=
  ∀ X Y, Disjoint X Y → maximum C q F X ∅ + loss C q F Y ≤
    max (maximum C q F ∅ ∅) (loss C q F ∅) + spare (capacity q) X Y

theorem fixed_iff : FixedTest C q F ↔ DirectionTest C q F := by
  simp only [FixedTest,maximum_eq,loss_eq,DirectionTest,upperCount]

variable [CharZero K] [FiniteDimensional K V] [FiniteDimensional K U]

theorem formula :
    ∃ u : Arrangement q,
      (∀ X : Finset (Odd q), kX C (rebase q u) F X = maximum C q F X ∅) ∧
      (∀ Y : Finset (Odd q), zY C (rebase q u) F Y = loss C q F Y) ∧
      (FixedTest C q F ↔ OddTest C (rebase q u) F) := by
  obtain ⟨u,l,m,a,b⟩ := even_restrictions C q F
  refine ⟨u,fun X => (a X).trans (maximum_eq C q F X ∅).symm,
    fun Y => (b Y).trans (loss_eq C q F Y).symm,?_⟩
  rw [fixed_iff,DirectionTest,OddTest]
  refine forall_congr' fun X => forall_congr' fun Y => forall_congr' fun _ => ?_
  rw [a X,b Y,l,m]
  rfl

end Cluster

end
end EPI.Quartet
