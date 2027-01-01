import EPI.QuartetChanges
import EPI.MatchSpaces

/-! The exact equivalence between the disjoint-pair test and simultaneous
counts for the two concrete families in Part II §9. No genericity assumption
on either matrix is needed here. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

open EPI.Leading EPI.Collision EPI.Matching LinearMap
namespace Cluster
variable {V U I : Type*} [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
  (C : V →ₗ[K] U) (q : I → Cluster K) (F : I → ∀ j, V →ₗ[K] Layer K j)
  [DecidableEq I]

def capacity (i : Odd q) := (q i.val).v.core.b - 1
abbrev k := finrank K (ker (T C q F 0))
abbrev z := coker (T C q F 0)
abbrev kX (X : Finset (Odd q)) :=
  finrank K (strengthened (restriction C q F) X)
abbrev zY (Y : Finset (Odd q)) :=
  coker (relaxed (T C q F 0) (insertion q U) Y)

variable [Fintype I] [FiniteDimensional K V] [FiniteDimensional K U]

def OddTest : Prop := ∀ X Y, Disjoint X Y →
  kX C q F X + zY C q F Y ≤ max (k C q F) (z C q F) + spare (capacity q) X Y

def Counts (x : Odd q → ℕ) : Prop :=
  x ≤ capacity q ∧ ∑ i, x i = min (k C q F) (z C q F) ∧
    (∀ X : Finset (Odd q), ∑ i ∈ X, x i ≤ k C q F - kX C q F X) ∧
    (∀ Y : Finset (Odd q), ∑ i ∈ Y, x i ≤ z C q F - zY C q F Y)

theorem odd_counts : OddTest C q F ↔ ∃ x, Counts C q F x := by
  let H := fun i : Odd q => range (restriction C q F i).dualMap
  let L := fun i : Odd q => range (projected C q F i)
  have e := space_counts H L (a:=min (k C q F) (z C q F)) (c:=capacity q)
  have u : ∀ X, size H X = k C q F - kX C q F X := rank_P C q F
  have v : ∀ Y, size L Y = z C q F - zY C q F Y := rank_Q C q F
  simp_rw [u,v] at e
  refine Iff.trans ?_ e.symm
  unfold OddTest
  refine forall_congr' fun X => forall_congr' fun Y => imp_congr_right fun _ => ?_
  have l : kX C q F X ≤ k C q F := Submodule.finrank_le _
  have r : zY C q F Y ≤ z C q F := by
    have h := relax_dimension (T C q F 0) (insertionSpace (insertion q U) Y)
    unfold zY z relaxed
    omega
  omega

end Cluster

end
end EPI.Quartet
