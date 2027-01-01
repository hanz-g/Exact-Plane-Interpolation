import EPI.EvenTraces

/-! The realized pencil and the fixed divisor describe exactly the
modified critical subspace. No other row changes. -/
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

variable [CharZero K] (u : Arrangement q)

theorem at_even (i : Even q) :
    (rebase q u i.val).allowed (q i.val).v.l =
      multiple (q i.val).fixed
        (pencil (u i).a (u i).b (u i).c (u i).d (price q i)) := by
  rw [use_even]
  change (q i.val).v.target (u i).a (u i).b (u i).c (u i).d _ = _
  rw [Diagram.target_zero,Diagram.part,Diagram.tailSpace,
    ite_eq_left ⟨rfl,i.property⟩,(u i).factors]
  rfl

theorem inside_loose (i : I) (j : ℕ) :
    (rebase q u i).allowed j ≤ (q i).loose j := by
  by_cases e : (q i).v.core.even = true ∧ j = (q i).v.l
  · have h := e.1
    rw [e.2,at_even q u ⟨i,h⟩,loose,ite_eq_left ⟨h,rfl⟩]
    exact Submodule.map_mono (pencil_forms (u ⟨i,h⟩).general _)
  · exact (away q u i j e).le

theorem in_free : ker (T C (rebase q u) F 0) ≤ free C q F := by
  intro x hx
  obtain ⟨h,b⟩ := (central C (rebase q u) F x).mp hx
  exact ⟨h,fun i j => inside_loose q u i j (b i j)⟩

theorem see_window (x : free C q F) (i : Even q) :
    evenTrace C q F i x ∈ screens q u i ↔
      form K (q i.val).v.l (F i.val (q i.val).v.l x.val) ∈
        (rebase q u i.val).allowed (q i.val).v.l := by
  rw [screens,in_window (u i).general,at_even,← even_formula C q F i x,mem_multiple]
  constructor
  · exact fun e => ⟨_,e,rfl⟩
  · rintro ⟨z,hz,h⟩
    exact (mul_left_cancel₀ (q i.val).fixed_ne h) ▸ hz

end Cluster

end
end EPI.Quartet
