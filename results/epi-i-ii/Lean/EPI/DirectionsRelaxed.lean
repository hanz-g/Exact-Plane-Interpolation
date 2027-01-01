import EPI.DirectionsExtra

/-! Relaxation is the replacement of precisely the row of degree ℓ−1
by the multiple of the three additional linear factors. -/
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

def openRow (i : I) (j : ℕ) : Submodule K (R K) := by
  classical
  exact if (∃ t : B, t.val.val = i) ∧ j = (q i).v.l - 1 then
    (q i).v.insertRow (q i).a (q i).b (q i).c (q i).d
  else (q i).loose j

omit [DecidableEq I] in
theorem inserted_iff (o : Cluster K) (f : R K) :
    f ∈ o.v.insertRow o.a o.b o.c o.d ↔ ∃ z : o.Insert, f + o.sourceForm z = 0 := by
  rw [Diagram.insertRow,mem_multiple]
  constructor
  · rintro ⟨g,h,rfl⟩
    refine ⟨-⟨g,h⟩,?_⟩
    rw [map_neg]
    exact add_neg_cancel _
  · rintro ⟨z,hz⟩
    refine ⟨(-z).val,(-z).property,?_⟩
    change o.sourceForm (-z) = f
    rw [map_neg,eq_neg_of_add_eq_zero_left hz]

theorem selected (i : B) :
    openRow q B i.val.val ((q i.val.val).v.l-1) =
      (q i.val.val).v.insertRow (q i.val.val).a (q i.val.val).b (q i.val.val).c
        (q i.val.val).d := by
  rw [openRow,ite_eq_left ⟨⟨i,rfl⟩,rfl⟩]

theorem to_openRow (z : Inputs q B) (i : I) (j : ℕ) (v : Layer K j)
    (h : form K j (v + extraColumns q B z i j) ∈ (q i).loose j) :
    form K j v ∈ openRow q B i j := by
  rw [openRow]
  by_cases e : ∃ t : B, t.val.val = i
  · obtain ⟨t,rfl⟩ := e
    rw [extra_on] at h
    by_cases r : j = (q t.val.val).v.l-1
    · subst j
      rw [ite_eq_left ⟨⟨t,rfl⟩,rfl⟩,inserted_iff]
      rw [loose_before _ t.val.property.2,Submodule.mem_bot,map_add,
        extra_before _ t.val.property.2] at h
      exact ⟨_,h⟩
    · rw [ite_eq_right (fun k => r k.2)]
      rwa [extra_other _ _ _ r,add_zero] at h
  · rw [ite_eq_right (fun k => e k.1)]
    rwa [extra_off q B i e,Pi.zero_apply,add_zero] at h

end Cluster

end
end EPI.Quartet
