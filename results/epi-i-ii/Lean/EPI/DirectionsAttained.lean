import EPI.DirectionsFinite

/-! The maximum is attained with nonnegative difference, even when all
terms are nonpositive. These two statements remove saturating subtraction. -/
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

variable [Fintype I]

def sections (J : Finset (Even q)) :=
  finrank K (prescribed C q F (orderAt q A B J))

def fee (J : Finset (Even q)) := ∑ i ∈ Finset.univ \ J, price q i

theorem maximum_le_iff (h : Disjoint A B) (a : ℕ) :
    maximum C q F A B ≤ a ↔ ∀ J, sections C q F A B J ≤ a + fee q J := by
  rw [maximum_prescribed C q F A B h,Finset.sup_le_iff]
  simp only [Finset.mem_univ,forall_true_left,Nat.sub_le_iff_le_add,fee,sections]

theorem attains (h : Disjoint A B) :
    ∃ J, sections C q F A B J = maximum C q F A B + fee q J := by
  have a := (maximum_le_iff C q F A B h _).mp le_rfl
  by_cases e : maximum C q F A B = 0
  · have b := a Finset.univ
    have z : fee q Finset.univ = 0 := by simp [fee]
    exact ⟨Finset.univ,by omega⟩
  obtain ⟨J,_,r⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun J => sections C q F A B J - fee q J)
  have l : maximum C q F A B = sections C q F A B J - fee q J :=
    (maximum_prescribed C q F A B h).trans r
  exact ⟨J,by omega⟩

theorem no_even [IsEmpty (Even q)] (h : Disjoint A B) :
    maximum C q F A B = sections C q F A B ∅ := by
  obtain ⟨J,l⟩ := attains C q F A B h
  have t : J = ∅ := Subsingleton.elim _ _
  rw [t] at l
  have z : fee q ∅ = 0 := by simp [fee]
  omega

end Cluster

end
end EPI.Quartet
