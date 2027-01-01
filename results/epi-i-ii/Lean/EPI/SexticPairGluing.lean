import EPI.SexticPairCounts

/-! Theorem 9.2 applied to the sextic of Part II. The two quartets give
29 jet equations on 28 coefficients. The conclusion is on the original plane. -/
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

theorem inputs :
    PolynomialTest (marks K) (fun _ => 1) (pair K) 6 :=
  (polynomial_iff ..).mpr ((fixed_counts ..).mpr ⟨_,counts K⟩)

theorem maximal : genericExact K data 7 := by
  rw [← data_eq K]
  exact polynomial_gluing _ _ _ 6 (separated K) (inputs K) K

theorem injective :
    principalGood (fun p : Labels (Fin 4) Bool → K × K =>
      Function.Injective p ∧ Function.Injective (atSites data p 7)) := by
  obtain ⟨P,t,h⟩ := maximal K
  refine ⟨P,t,fun p hp => ⟨(h p hp).1,(space_empty ..).mp ?_⟩⟩
  have e := (h p hp).2
  rw [planeExact,twenty_nine] at e
  exact e

theorem special :
    k (single K) (pair K) (outerJets K) = 2 ∧ z (single K) (pair K) (outerJets K) = 3 := by
  obtain ⟨u,l,m,_⟩ := realizes (single K) (pair K) (outerJets K)
  have e : rebase (pair K) u = pair K := by
    funext i
    cases i <;> rfl
  rw [e] at l m
  rw [l,m]
  simp [kFixed,zFixed,k_eq,z_eq,inserted]

theorem four_k :
    (large K ∅ ∅, large K {named K false} ∅, large K {named K true} ∅, large K Finset.univ ∅) =
    (2,0,0,0) := by
  have : Nonempty (Odd (pair K)) := ⟨named K false⟩
  simp [k_formula]

end Sextic

end
end EPI.Quartet
