import EPI.EvenModified

/-! The cokernel of the relaxed problem from the index change. Each
inserted summand has dimension h−3 in its original quotient. -/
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

theorem quotient_index {Z : Type*} [AddCommGroup Z] [Module K Z]
    [FiniteDimensional K V] [FiniteDimensional K Z]
    (E : V →ₗ[K] Z) (L : Submodule K Z) :
    finrank K (ker (L.mkQ.comp E)) + finrank K Z =
      finrank K V + finrank K L + coker (L.mkQ.comp E) := by
  have a := (L.mkQ.comp E).finrank_range_add_finrank_ker
  have b := (range (L.mkQ.comp E)).finrank_quotient_add_finrank
  have c := L.finrank_quotient_add_finrank
  unfold coker
  omega

variable [Fintype I]

def targetSize (U : Type*) [AddCommGroup U] [Module K U] :=
  finrank K U + ∑ i, jetLength (q i).v.w

def inserted (B : Finset (Odd q)) := ∑ i : B, ((q i.val.val).v.core.h - 3)

variable [FiniteDimensional K V] [FiniteDimensional K U]

theorem initial_index :
    z C q F = k C q F + targetSize (K:=K) q U - finrank K V := by
  have h : k C q F + targetSize (K:=K) q U = finrank K V + z C q F := dimension C q F
  rw [h,Nat.add_sub_cancel_left]

variable [DecidableEq I]

theorem modified_index (B : Finset (Odd q)) :
    zY C q F B = k (singlesMore C q F ∅ B) q (jetsMore q F B) +
      targetSize (K:=K) q U - (finrank K V + inserted q B) := by
  have r : finrank K (Output q U) = targetSize (K:=K) q U := by
    have h := Many.target_rank (U:=U) (K:=K) (blocks q F)
    simp_rw [target_dimension] at h
    exact h
  let E : V →ₗ[K] Output q U := T C q F 0
  have h := quotient_index E (insertionSpace (insertion q U) B)
  rw [r,put_rank] at h
  rw [relaxed_dimension]
  exact (Nat.add_sub_cancel_left _ _).symm.trans
    (congrArg (fun n => n - (finrank K V + inserted q B)) h.symm)

end Cluster

end
end EPI.Quartet
