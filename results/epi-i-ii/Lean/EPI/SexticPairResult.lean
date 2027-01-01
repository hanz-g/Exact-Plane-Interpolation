import EPI.SexticPairGluing

/-! The actual zero-order matrix has the two stated tables. All indices
refer to the same matrix; the general jet map has trivial kernel. -/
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

theorem unchanged_pair (u : Arrangement (pair K)) : rebase (pair K) u = pair K := by
  funext i
  cases i <;> rfl

theorem restriction_tables :
    kX (single K) (pair K) (outerJets K) S = large K S ∅ ∧
      zY (single K) (pair K) (outerJets K) S = missing K S := by
  obtain ⟨u,a,b,_⟩ := formula (single K) (pair K) (outerJets K)
  have h := a S
  have t := b S
  change _ = maximum (single K) (pair K) (outerJets K) S ∅ at h
  change _ = loss (single K) (pair K) (outerJets K) S at t
  rw [large,best_eq _ _ _ _ _ _ (by simp),missing,defect_eq]
  have m (q : Bool → Cluster K) (e : q = pair K) :
      ∀ (X : Finset (Odd q)) (Y : Finset (Odd (pair K))), HEq X Y →
        kX (single K) q (outerJets K) X = kX (single K) (pair K) (outerJets K) Y ∧
        zY (single K) q (outerJets K) X = zY (single K) (pair K) (outerJets K) Y := by
    subst q
    intro X Y a
    rw [eq_of_heq a]
    exact ⟨rfl,rfl⟩
  have c := m _ (unchanged_pair K u) S S HEq.rfl
  exact ⟨c.1.symm.trans h,c.2.symm.trans t⟩

end Sextic

end
end EPI.Quartet
