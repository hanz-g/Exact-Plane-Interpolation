import EPI.SeamProductCompatible

/-! An arbitrary section determines an orthogonal partition of unity. -/
namespace EPI.Incidence.Coble.BridgeProduct
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.Moments EPI.Incidence.Coble.LabelFrame EPI.Incidence.Coble.NewtonFrame
open EPI.Incidence.Coble.SplitSections
open EPI.Incidence.Coble.ProjectiveRows
open Polynomial Bridge
variable {A B K : Type*} [CommRing A] [CommRing B] [Field K] {e : FieldOfDefinition →+* K}
variable {ι : Type*} [Fintype ι] {f : ι → A} {i j : ι} {σ : A →+* B}

variable {U V : Matrix2 A} {S T : Bin A} {r : Fin 11 → A}
variable {a b c d u v x y : A}

def indicator (A : Type*) [CommRing A] (i : Fin 11) : Fin 11 → A := fun j => if i = j then 1 else 0

theorem indicator_sum : ∑ i, indicator A i = 1 := by
  funext j
  simp [indicator]

theorem indicator_square (i : Fin 11) : indicator A i * indicator A i = indicator A i := by
  funext j
  by_cases h : i = j <;> simp [indicator,h]

theorem indicator_off {i j : Fin 11} (h : i ≠ j) : indicator A i * indicator A j = 0 := by
  funext k
  by_cases w : i = k
  · subst k
    simp [indicator,h.symm]
  simp [indicator,w]

theorem indicator_mul (i : Fin 11) (v : Fin 11 → A) :
    indicator A i * v = indicator A i * algebraMap A (Fin 11 → A) (v i) := by
  funext j
  by_cases h : i = j
  · subst j
    rfl
  simp [indicator,h]

theorem partitions (f : (Fin 11 → A) →ₐ[A] A) :
    (∑ i, f (indicator A i)) = 1 ∧
    (∀ i, IsIdempotentElem (f (indicator A i))) ∧
    (∀ i j, i ≠ j → f (indicator A i) * f (indicator A j) = 0) ∧
    (∀ v, f v = ∑ i, f (indicator A i)*v i) := by
  refine ⟨by rw [← map_sum,indicator_sum,map_one],fun i => ?_,fun i j h => ?_,fun v => ?_⟩
  · change f _ * f _ = _
    rw [← map_mul,indicator_square]
  · rw [← map_mul,indicator_off h,map_zero]
  calc
    f v = f ((∑ i, indicator A i)*v) := by rw [indicator_sum,one_mul]
    _ = _ := by
      rw [sum_mul,map_sum]
      apply sum_congr rfl
      intro i _
      rw [indicator_mul,map_mul,f.commutes]
      rfl
end
end EPI.Incidence.Coble.BridgeProduct
