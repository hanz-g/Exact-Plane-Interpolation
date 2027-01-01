import EPI.EvenPosition
import EPI.QuartetGluing

/-! Substitute the attainable maxima into the disjoint-subset criterion.
No positions of even pencils are part of the numerical test. -/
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

open EPI.Matching

def DirectionTest : Prop :=
  ∀ X Y, Disjoint X Y → upperCount C q F X + lowerCount C q F Y ≤
    max (upperCount C q F ∅) (lowerCount C q F ∅) + spare (capacity q) X Y

variable [CharZero K] [FiniteDimensional K V] [FiniteDimensional K U]

theorem choose_for_test :
    ∃ u : Arrangement q, DirectionTest C q F ↔ OddTest C (rebase q u) F := by
  obtain ⟨u,l,m,a,b⟩ := even_restrictions C q F
  refine ⟨u,?_⟩
  unfold DirectionTest OddTest
  apply forall_congr'
  intro X
  apply forall_congr'
  intro Y
  apply forall_congr'
  intro _
  change _ ↔ kX C (rebase q u) F X + zY C (rebase q u) F Y ≤
    max (k C (rebase q u) F) (z C (rebase q u) F) + spare (capacity q) X Y
  rw [a X,b Y,l,m]

theorem direction_gluing (h : DirectionTest C q F) :
    ∃ (u : Arrangement q) (r : ∀ i, Motion (rebase q u i)) (s : I → Scale K),
      ∀ (L : Type*) [Field L] [Algebra (PowerSeries K) L] [IsFractionRing (PowerSeries K) L],
        finrank L (ker (genericMap L (raw C (rebase q u) F r s))) =
          finrank K V - targetSize (K:=K) q U := by
  obtain ⟨u,g⟩ := choose_for_test C q F
  exact ⟨u,odd_gluing C (rebase q u) F (g.mp h)⟩

end Cluster

end
end EPI.Quartet
