import EPI.DirectionsSelect

/-! A test solely in terms of round orders with clipped -1 entries.
Every row is expressed as ordinary vanishing or homogeneous divisibility. -/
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

variable (J : Finset (Even q))

theorem at_iff (h : Disjoint A B) (i : I) (y : Jets K) :
    (∀ j, form K j (y j) ∈ (orderAt q A B J i).rowSpace (q i) j) ↔
      (raises q A J i → y (q i).v.l = 0) ∧ ∀ j, form K j (y j) ∈ openRow q B i j := by
  by_cases e : lowers q B i
  · simp only [orderAt,ite_eq_left e,down_rows q B i e,separate_changes q A B J h i e,
      false_implies,true_and]
  simp only [orderAt,ite_eq_right e,ordinary_rows q B i e]
  by_cases r : raises q A J i
  · rw [ite_eq_left r,up_rows,imp_iff_right r]
  · simp only [r,ite_false,false_implies,true_and]

def prescribed (p : I → Orders) : Submodule K V :=
  ker C ⊓ ⨅ i, ⨅ j, ((p i).rowSpace (q i) j).comap ((form K j).comp (F i j))

omit [DecidableEq I] in
theorem prescribed_iff (p : I → Orders) (x : V) :
    x ∈ prescribed C q F p ↔
      C x = 0 ∧ ∀ i j, form K j (F i j x) ∈ (p i).rowSpace (q i) j := by
  simp only [prescribed,Submodule.mem_inf,mem_ker,Submodule.mem_iInf,Submodule.mem_comap,comp_apply]

theorem prescribed_eq (h : Disjoint A B) :
    prescribed C q F (orderAt q A B J) = directionSpace C q F A B J := by
  ext x
  rw [prescribed_iff]
  constructor
  · rintro ⟨hx,l⟩
    have e (i : I) := (at_iff q A B J h i (fun j => F i j x)).mp (l i)
    exact ⟨hx,fun i => (e i.val.val).1 (.inl ⟨i,rfl⟩),
      fun i hi => (e i.val).1 (.inr ⟨⟨i,hi⟩,rfl⟩),fun i => (e i).2⟩
  · rintro ⟨hx,a,e,g⟩
    refine ⟨hx,fun i => (at_iff q A B J h i (fun j => F i j x)).mpr ⟨?_,g i⟩⟩
    rintro (⟨t,rfl⟩|⟨t,rfl⟩)
    · exact a t
    · exact e t.val t.property

end Cluster

end
end EPI.Quartet
