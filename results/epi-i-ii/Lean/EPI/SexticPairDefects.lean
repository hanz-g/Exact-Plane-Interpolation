import EPI.SexticPairBest

/-! The two insertions have sizes two and one. Evaluate the four
cokernel dimensions by the exact index, retaining the actual labels. -/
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

abbrev missing : ℕ := defect (marks K) (fun _ => 1) (pair K) 6 S

def data : Labels (Fin 4) Bool → ℕ :=
  Sum.elim (fun _ => 1) (fun x => (v x.1).w x.2)

theorem data_eq : totalWeight (fun _ : Fin 4 => 1) (pair K) = data := by
  funext x
  cases x <;> rfl

theorem twenty_nine : jetLength data = 29 := by decide +kernel

theorem insertion_sum :
    inserted (pair K) S = ∑ i ∈ S, ((pair K i.val).v.core.h-3) := by
  exact Finset.sum_attach S (fun i => (pair K i.val).v.core.h-3)

theorem insertion_size :
    inserted (pair K) S = (if named K false ∈ S then 2 else 0) +
      (if named K true ∈ S then 1 else 0) := by
  let f : Odd (pair K) → ℕ := fun i => (pair K i.val).v.core.h-3
  have t := Finset.sum_ite_mem Finset.univ S f
  rw [Finset.univ_inter,← (named K).sum_comp,Fintype.sum_bool] at t
  rw [insertion_sum]
  exact t.symm.trans (Nat.add_comm _ _)

theorem z_formula : missing K S = 3 - inserted (pair K) S := by
  rw [missing,defect,data_eq,twenty_nine]
  change large K ∅ S + 29 - (28 + inserted (pair K) S) = _
  rw [relaxed_two]
  omega

theorem four :
    (missing K ∅, missing K {named K false}, missing K {named K true}, missing K Finset.univ) =
    (3,1,2,0) := by
  have e : named K false ≠ named K true := (named K).injective.ne (by decide)
  simp [z_formula,insertion_size,e,e.symm]

end Sextic

end
end EPI.Quartet
