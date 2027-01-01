import EPI.EvenUpper

/-! Support of the insertion columns and their values in the original
homogeneous layers. -/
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

variable [DecidableEq I] (A B : Finset (Odd q))

theorem extra_on (i : B) (z : Inputs q B) :
    extraColumns q B z i.val.val = (q i.val.val).extraLayer (z i) := by
  let E : (I → Jets K) →ₗ[K] Jets K := proj i.val.val
  change E (extraColumns q B z) = _
  rw [extraColumns,LinearMap.sum_apply,map_sum,Finset.sum_eq_single i]
  · simp [E]
  · intro j _ ne
    have a : i.val.val ≠ j.val.val := fun h => ne (Subtype.ext (Subtype.ext h.symm))
    simp [E,a]
  · simp

theorem extra_off (i : I) (h : ¬ ∃ t : B, t.val.val = i) (z : Inputs q B) :
    extraColumns q B z i = 0 := by
  change (proj i : (I → Jets K) →ₗ[K] Jets K) (extraColumns q B z) = _
  rw [extraColumns,LinearMap.sum_apply,map_sum]
  apply Finset.sum_eq_zero
  intro t _
  have a : i ≠ t.val.val := fun r => h ⟨t,r.symm⟩
  simp [a]

omit [DecidableEq I] in
theorem extra_before (o : Cluster K) (l : 4 ≤ o.v.core.h) (z : o.Insert) :
    form K (o.v.l-1) (o.extraLayer z (o.v.l-1)) = o.sourceForm z := by
  simp only [extraLayer,comp_apply,single_apply,Pi.single_eq_same]
  exact form_of_coeff (o.source_mem l z)

omit [DecidableEq I] in
theorem extra_other (o : Cluster K) (z : o.Insert) (j : ℕ) (e : j ≠ o.v.l-1) :
    o.extraLayer z j = 0 := by simp [extraLayer,e]

omit [DecidableEq I] in
theorem loose_before (o : Cluster K) (l : 4 ≤ o.v.core.h) : o.loose (o.v.l-1) = ⊥ := by
  have e : o.v.l-1 < o.v.l := by unfold Diagram.l; omega
  rw [loose,ite_eq_right (fun h => e.ne h.2),allowed,Diagram.target,ite_eq_left e]

end Cluster

end
end EPI.Quartet
