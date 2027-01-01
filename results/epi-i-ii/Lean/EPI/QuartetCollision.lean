import EPI.QuartetRows
import BiranIICollisionRank

/-! A finite collision test at four points. The cutoff and all the inner sizes are explicit. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

open LinearMap
namespace Diagram
variable (v : Diagram)

def square (K : Type*) [Field K] : Fin 4 → K × K := sites (0,0) (1,0) (0,1) (1,1)

theorem square_general (K : Type*) [Field K] :
    General ((0,0) : K × K) (1,0) (0,1) (1,1) := by
  constructor <;> simp [area]

theorem square_inj (K : Type*) [Field K] : Function.Injective (square K) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [square,sites]

variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (F : ∀ j, V →ₗ[K] Layer K j)

def bound :=
  finrank K (orderFlag F v.cutoff) +
    ∑ j ∈ Finset.range v.cutoff, (outerSize F j - v.rowCount j)

def Comparable : Prop :=
  (orderFlag F v.cutoff = ⊥ ∧ ∀ j < v.cutoff, outerSize F j ≤ v.rowCount j) ∨
  (∀ j < v.cutoff, v.rowCount j ≤ outerSize F j)

theorem bound_eq (u : v.Comparable F) : v.bound F = finrank K V - jetLength v.w := by
  have z := v.total_rows (square_general K) v.cutoff le_rfl
  have a := (orderFlag F v.cutoff).finrank_le
  have b := outer_sum F v.cutoff
  rcases u with ⟨hs,h⟩|h
  · have g := Finset.sum_le_sum (s:=Finset.range v.cutoff) (fun i hi => h i (Finset.mem_range.mp hi))
    have e : ∑ j ∈ Finset.range v.cutoff, (outerSize F j - v.rowCount j) = 0 :=
      Finset.sum_eq_zero (fun i hi => Nat.sub_eq_zero_of_le (h i (Finset.mem_range.mp hi)))
    rw [hs,finrank_bot] at b
    rw [bound,e,hs,finrank_bot]
    omega
  · have e : (∑ j ∈ Finset.range v.cutoff, (outerSize F j - v.rowCount j)) +
        (∑ j ∈ Finset.range v.cutoff, v.rowCount j) = ∑ j ∈ Finset.range v.cutoff, outerSize F j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i hi => Nat.sub_add_cancel (h i (Finset.mem_range.mp hi))
    unfold bound
    omega

variable {A U : Type*} [CharZero K] [CommRing A] [Algebra K A]
  (T : Frame K A) (ev : U → A →ₐ[K] K) (C : V →ₗ[K] A) (u : U)

theorem chart_bound (sep : ∀ a, (∀ z, ev z a = 0) → a = 0)
    (ht : ∀ z, cotangentSpan T (ev z)) :
    principalOn (chartEval ev) (fun x : Fin 4 → U => Function.Injective x ∧
      finrank K (fatAtMany ev C v.w x) ≤ v.bound (chartSymbol T ev C u)) := by
  obtain ⟨P,hP,hx⟩ := chart_collision T ev C u v.w sep (square K) (square_inj K) v.cutoff
  refine ⟨P,hP,fun x h => ⟨(hx x h).1,?_⟩⟩
  have e := (hx x h).2
  rw [chart_ker_is_fat ev C T (fun z => cotangent_euler _ _ (ht z))] at e
  simp_rw [square,v.rows (square_general K)] at e
  exact e

theorem maximal (sep : ∀ a, (∀ z, ev z a = 0) → a = 0)
    (ht : ∀ z, cotangentSpan T (ev z)) (cmp : v.Comparable (chartSymbol T ev C u)) :
    principalOn (chartEval ev) (fun x : Fin 4 → U => Function.Injective x ∧
      finrank K (fatAtMany ev C v.w x) = finrank K V - jetLength v.w) := by
  obtain ⟨P,hP,hx⟩ := v.chart_bound T ev C u sep ht
  refine ⟨P,hP,fun x h => ⟨(hx x h).1,le_antisymm ((hx x h).2.trans_eq (v.bound_eq _ cmp)) ?_⟩⟩
  rw [← chart_ker_is_fat ev C T (fun z => cotangent_euler _ _ (ht z))]
  have a := (chartJets T ev C v.w x).finrank_range_add_finrank_ker
  have b := (range (chartJets T ev C v.w x)).finrank_le
  rw [target_dimension] at b
  omega

end Diagram

end
end EPI.Quartet
