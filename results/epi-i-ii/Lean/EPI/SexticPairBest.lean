import EPI.SexticPairRelaxed

/-! With no even centers the maximum has only one term. Compute every
raised and relaxed kernel, including the empty and full subsets. -/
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

abbrev large (S T : Finset (Odd (pair K))) :=
  best (marks K) (fun _ => 1) (pair K) 6 S T

theorem one_term (S T : Finset (Odd (pair K))) (h : Disjoint S T) :
    large K S T = finrank K (model K (orderAt (pair K) S T ∅)) := by
  rw [large,best_eq _ _ _ _ _ _ h,no_even _ _ _ _ _ h,Cluster.sections,model,planeSystem_rank]

theorem relaxed_two : large K ∅ S = 2 := by
  rw [one_term _ _ _ (by simp),relaxed_model,ordinary_dim]

theorem higher_zero (t : S.Nonempty) : model K (orderAt (pair K) S ∅ ∅) = ⊥ := by
  rw [raised_model]
  apply vanished
  intro f h
  obtain ⟨d,u,v,l⟩ := ordinary_iff.mp h
  obtain ⟨i,hi⟩ := t
  obtain ⟨b,rfl⟩ := (named K).surjective i
  cases b
  · rw [ite_eq_left hi] at u
    have h' : f ∈ ordinary K 6 6 4 :=
      ordinary_iff.mpr ⟨d,u,Ideal.pow_le_pow_right (by omega) v,l⟩
    rwa [raised_first,Submodule.mem_bot] at h'
  · rw [ite_eq_left hi] at v
    have h' : f ∈ ordinary K 6 5 5 :=
      ordinary_iff.mpr ⟨d,Ideal.pow_le_pow_right (by omega) u,v,l⟩
    rwa [raised_second,Submodule.mem_bot] at h'

theorem k_formula : large K S ∅ = if S = ∅ then 2 else 0 := by
  split
  · next e => rw [e,relaxed_two]
  · next e =>
      rw [one_term _ _ _ (by simp),higher_zero K S (Finset.ne_empty_iff_nonempty.mp e)]
      simp

end Sextic

end
end EPI.Quartet
