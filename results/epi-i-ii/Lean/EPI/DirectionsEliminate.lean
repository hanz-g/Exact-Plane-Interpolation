import EPI.DirectionsRelaxed

/-! Existence and uniqueness of the auxiliary insertion columns, all
orders at once. They contribute no extra dimension to the maximum. -/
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

theorem fill_rows (x : V) (h : ∀ i j, form K j (F i j x) ∈ openRow q B i j) :
    ∃ z : Inputs q B, ∀ i j, form K j (jetsMore q F B i j (x,z)) ∈ (q i).loose j := by
  have g (t : B) : ∃ z : (q t.val.val).Insert, form K ((q t.val.val).v.l-1)
      (F t.val.val ((q t.val.val).v.l-1) x) + (q t.val.val).sourceForm z = 0 := by
    have l := h t.val.val ((q t.val.val).v.l-1)
    rwa [selected,inserted_iff] at l
  choose z hz using g
  refine ⟨z,fun i j => ?_⟩
  change form K j (F i j x + extraColumns q B z i j) ∈ _
  have l := h i j
  rw [openRow] at l
  by_cases e : ∃ t : B, t.val.val = i
  · obtain ⟨t,rfl⟩ := e
    rw [extra_on]
    by_cases r : j = (q t.val.val).v.l-1
    · subst j
      rw [map_add,extra_before _ t.val.property.2,hz]
      exact zero_mem _
    · rw [extra_other _ _ _ r,add_zero]
      rwa [ite_eq_right (fun k => r k.2)] at l
  · rw [extra_off q B i e,Pi.zero_apply,add_zero]
    rwa [ite_eq_right (fun k => e k.1)] at l

theorem columns_unique (z : Inputs q B)
    (h : ∀ i j, form K j (extraColumns q B z i j) ∈ (q i).loose j) : z = 0 := by
  funext i
  have l := h i.val.val ((q i.val.val).v.l-1)
  rw [extra_on,loose_before _ i.val.property.2,Submodule.mem_bot,
    extra_before _ i.val.property.2] at l
  apply (q i.val.val).row_injective i.val.property.2
  change (q i.val.val).row (z i) = (q i.val.val).row 0
  let o := q i.val.val
  exact congrArg (fun f : R K =>
    (symbolKernel o.jets (o.v.l-1)).mkQ (layerCoeff K (o.v.l-1) f))
      (l.trans (map_zero o.sourceForm).symm)

theorem extra_even (i : Even q) (z : Inputs q B) : extraColumns q B z i.val = 0 := by
  apply extra_off
  rintro ⟨t,h⟩
  have v := t.val.property.1
  rw [h,i.property] at v
  contradiction

end Cluster

end
end EPI.Quartet
