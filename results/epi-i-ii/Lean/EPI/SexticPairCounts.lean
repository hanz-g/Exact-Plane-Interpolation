import EPI.SexticPairDefects

/-! The precise choice (1,1) of (9.2) works on the original fixed-direction
systems. This supplies a witness, not just the disjoint-subset bound. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

open EPI.Leading EPI.Collision LinearMap EPI.Plane EPIShared.ActualAtSitesMatrix
namespace Sextic
variable {p q r : K × K} {i j n : ℕ}

open Cluster
variable (K : Type*) [Field K] [CharZero K]
  (S : Finset (Odd (pair K)))

abbrev single := planeC (marks K) (fun _ => 1) 7
abbrev outerJets := planeF (marks K) 7

theorem one_cost : S.card ≤ inserted (pair K) S := by
  rw [insertion_sum,show S.card = ∑ _i ∈ S, (1:ℕ) by simp]
  apply Finset.sum_le_sum
  intro i _
  have h := i.property.2
  omega

theorem k_eq :
    maximum (single K) (pair K) (outerJets K) S ∅ = if S = ∅ then 2 else 0 :=
  (best_eq (marks K) (fun _ => 1) (pair K) 6 S ∅ (by simp)).symm.trans (k_formula K S)

theorem z_eq :
    loss (single K) (pair K) (outerJets K) S = 3 - inserted (pair K) S :=
  (defect_eq (marks K) (fun _ => 1) (pair K) 6 S).symm.trans (z_formula K S)

theorem counts : FixedCounts (single K) (pair K) (outerJets K) (fun _ => 1) := by
  have a : kFixed (single K) (pair K) (outerJets K) = 2 := by simp [kFixed,k_eq]
  have b : zFixed (single K) (pair K) (outerJets K) = 3 := by simp [zFixed,z_eq,inserted]
  refine ⟨fun i => (cost K i).ge,?_,?_,?_⟩
  · simp [a,b,two]
  · intro X
    have e := X.card_le_univ
    rw [two] at e
    rw [a,k_eq]
    split
    · next h => simp [h]
    · simpa using e
  intro Y
  have e := Y.card_le_univ
  rw [two] at e
  rw [b,z_eq]
  have t := one_cost K Y
  simp only [Finset.sum_const,smul_eq_mul,mul_one]
  omega

end Sextic

end
end EPI.Quartet
