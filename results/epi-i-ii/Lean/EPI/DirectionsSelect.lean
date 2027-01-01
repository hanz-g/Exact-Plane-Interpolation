import EPI.DirectionsRows

/-! Read each set of index changes on the center and its three
ordered directions. Lowering and raising are disjoint. -/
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

def lowers (i : I) := ∃ t : B, t.val.val = i
def raises (i : I) := (∃ t : A, t.val.val = i) ∨ ∃ t : J, t.val.val = i

def orderAt (i : I) : Orders := by
  classical
  exact if lowers q B i then (q i).orders.down
    else if raises q A J i then (q i).orders.up else (q i).orders

omit [DecidableEq I] in
theorem separate_changes (h : Disjoint A B) (i : I) (e : lowers q B i) :
    ¬ raises q A J i := by
  obtain ⟨t,rfl⟩ := e
  rintro (⟨s,a⟩|⟨s,a⟩)
  · have eq : s.val = t.val := Subtype.ext a
    exact Finset.disjoint_left.mp h (eq ▸ s.property) t.property
  · have u := s.val.property
    rw [a,t.val.property.1] at u
    contradiction

theorem down_rows (i : I) (h : lowers q B i) (j : ℕ) :
    openRow q B i j = (q i).orders.down.rowSpace (q i) j := by
  obtain ⟨t,rfl⟩ := h
  by_cases e : j = (q t.val.val).v.l-1
  · subst j
    rw [selected,lowered_row]
  have l := t.val.property.2
  have p : 0 < (q t.val.val).orders.l := by
    unfold orders Diagram.l
    simp only
    omega
  rw [openRow,ite_eq_right (fun b => e b.2),loose_eq,Orders.down_far _ _ p _ e]

theorem ordinary_rows (i : I) (h : ¬ lowers q B i) (j : ℕ) :
    openRow q B i j = (q i).orders.rowSpace (q i) j := by
  rw [openRow,ite_eq_right (fun b => h b.1),loose_eq]

omit [DecidableEq I] in
theorem up_rows (o : Cluster K) (y : Jets K) :
    (∀ j, form K j (y j) ∈ o.orders.up.rowSpace o j) ↔
      y o.v.l = 0 ∧ ∀ j, form K j (y j) ∈ o.orders.rowSpace o j := by
  constructor
  · intro h
    have b := h o.v.l
    rw [raised_row,Submodule.mem_bot] at b
    refine ⟨form_injective K _ (b.trans (map_zero _).symm),fun j => ?_⟩
    by_cases e : j = o.v.l
    · rw [e,b]
      exact zero_mem _
    · rw [← Orders.up_far o o.orders j e]
      exact h j
  · rintro ⟨e,h⟩ j
    by_cases z : j = o.v.l
    · rw [z,e,map_zero];exact zero_mem _
    rw [Orders.up_far o o.orders j z]
    exact h j

end Cluster

end
end EPI.Quartet
