import EPI.EvenColumns

/-! Augmented central kernel and invariance of the added columns when
only the even centers move. -/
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

abbrev augmented := T (singlesMore C q F A B) q (jetsMore q F B) 0

theorem aug_iff (x : V) (z : Inputs q B) :
    (x,z) ∈ ker (augmented C q F A B) ↔
      (∀ i : A, F i.val.val (q i.val.val).v.l x = 0) ∧
        T C q F 0 x = -(putMany q U B z) := by
  rw [augmented,mem_ker,zero_term,zero_term,jetsMore_value,map_add,collect_all (U:=U)]
  let w : Stacked q := collect q fun i j => F i j x
  let y : Raised q A := fun i => F i.val.val (q i.val.val).v.l x
  change ((C x,y),w+(putMany q U B z).2) = ((0,0),0) ↔
    (∀ i, y i = 0) ∧ (C x,w) = (-(putMany q U B z).1,-(putMany q U B z).2)
  have e : y = 0 ↔ ∀ i, y i = 0 := funext_iff
  simp only [Prod.mk.injEq,put_fst,neg_zero,add_eq_zero_iff_eq_neg,e]
  tauto

variable [CharZero K] (u : Arrangement q)

omit [DecidableEq I] in
theorem extra_unchanged (i : Odd q) :
    (rebase q u i.val).extraLayer = (q i.val).extraLayer := by
  simp only [extraLayer,sourceForm,fixed,phi,rebase,atCenter,i.property.1,
    Bool.false_eq_true,↓reduceDIte]
  rfl

theorem columns_unchanged : extraColumns (rebase q u) B = extraColumns q B := by
  change (∑ i : B, (single K (fun _ : I => Jets K) i.val.val).comp
    (((rebase q u i.val.val).extraLayer).comp (proj i : Inputs q B →ₗ[K] _))) = _
  rw [extraColumns]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  exact congrArg (fun f : (q i.val.val).Insert →ₗ[K] Jets K =>
    (single K (fun _ : I => Jets K) i.val.val).comp (f.comp (proj i : Inputs q B →ₗ[K] _)))
      (extra_unchanged q u i.val)

theorem more_unchanged : jetsMore (rebase q u) F B = jetsMore q F B := by
  funext i j
  exact congrArg (fun f : Inputs q B →ₗ[K] (I → Jets K) =>
    (F i j).coprod (((proj j).comp (proj i)).comp f)) (columns_unchanged q B u)

end Cluster

end
end EPI.Quartet
