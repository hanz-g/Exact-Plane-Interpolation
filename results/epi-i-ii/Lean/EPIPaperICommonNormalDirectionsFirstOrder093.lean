import EPIPaperICommonNormalDirectionsTesting093
import Mathlib.Algebra.DualNumber

/-! I, 2.6. First-order section tests over the dual numbers. -/

namespace EPI.Incidence.NormalDirections
noncomputable section
set_option autoImplicit false
open Module IsLocalRing
open scoped Classical
variable {R : Type*} [CommRing R] [IsRegularLocalRing R]
variable {ι : Type*} {J : ι → Type*}

section
/-! I, 2.6. Actual maps into the dual numbers at a rational point. -/
open TrivSqZeroExt
variable (s : ResidueField R →+* R) (hs : Function.RightInverse s (residue R))
  (d : Module.Dual (ResidueField R) (CotangentSpace R))

/-- The constant term is taken in a fixed coefficient field. This is
the algebraic description of a rational base point. -/
def variation (x : R) : maximalIdeal R :=
  ⟨x - s (residue R x), (residue_eq_zero_iff _).mp (by rw [map_sub,hs _,sub_self])⟩

theorem variation_add (x y : R) :
    variation s hs (x+y) = variation s hs x + variation s hs y := by
  apply Subtype.ext
  change x + y - s (residue R (x + y)) =
    x - s (residue R x) + (y - s (residue R y))
  rw [map_add,map_add,add_sub_add_comm]

theorem variation_mul (x y : R) :
    variation s hs (x*y) = x • variation s hs y +
      s (residue R y) • variation s hs x := by
  apply Subtype.ext
  change x * y - s (residue R (x * y)) =
    x * (y - s (residue R y)) + s (residue R y) * (x - s (residue R x))
  rw [map_mul,map_mul,mul_sub,mul_sub,mul_comm (s _) x,mul_comm (s (residue R y)) (s _)]
  abel

def tangentValue : maximalIdeal R →ₗ[R] ResidueField R :=
  (d.restrictScalars R).comp (maximalIdeal R).toCotangent

def tangentMap : R →+* DualNumber (ResidueField R) where
  toFun x := (residue R x, tangentValue d (variation s hs x))
  map_zero' := by
    have e : variation s hs 0 = 0 := Subtype.ext (by
      change 0 - s (residue R 0) = 0
      rw [map_zero,map_zero,sub_zero])
    exact TrivSqZeroExt.ext (map_zero _) (by rw [snd_mk,e,map_zero,snd_zero])
  map_one' := by
    have e : variation s hs 1 = 0 := Subtype.ext (by
      change 1 - s (residue R 1) = 0
      rw [map_one,map_one,sub_self])
    exact TrivSqZeroExt.ext (map_one _) (by rw [snd_mk,e,map_zero,snd_one])
  map_add' x y := by
    refine TrivSqZeroExt.ext (map_add _ _ _) ?_
    rw [snd_mk,variation_add,map_add]
    rfl
  map_mul' x y := by
    refine TrivSqZeroExt.ext (map_mul _ _ _) ?_
    rw [snd_mk,variation_mul,map_add,map_smul,map_smul,Algebra.smul_def,
      Algebra.smul_def, ResidueField.algebraMap_eq, hs _,mul_comm (residue R y)]
    rfl

theorem tangent_entry (v : maximalIdeal R) :
    tangentMap s hs d v = TrivSqZeroExt.inr (d ((maximalIdeal R).toCotangent v)) := by
  have r := (residue_eq_zero_iff _).mpr v.property
  have h : variation s hs v = v := Subtype.ext (by
    change (v:R) - s (residue R v) = (v:R)
    rw [r,map_zero,sub_zero])
  exact TrivSqZeroExt.ext r (congrArg (tangentValue d) h)
end

section
/-! I, 2.6. The actual first-order lifting error equals the derivative of the column. -/
variable {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
  {I L : Type*} {f : M →ₗ[R] N}
open scoped TensorProduct
open TrivSqZeroExt
variable (D : Reduction f I L)
  (s : ResidueField R →+* R) (hs : Function.RightInverse s (residue R))
  (d : Module.Dual (ResidueField R) (CotangentSpace R))
attribute [-instance] TrivSqZeroExt.algebra' TrivSqZeroExt.module

/-- A first-order section restricting to the chosen generator. -/
def Reduction.FirstOrderSection (φ : R →+* DualNumber (ResidueField R)) : Prop :=
  letI _ :=  φ.toAlgebra
  ∃ x : DualNumber (ResidueField R) ⊗[R] M, f.baseChange (DualNumber (ResidueField R)) x = 0 ∧ fst (D.first x) = 1

/-- The normal component of the error of *any* tentative lift, with
no constraint imposed on its pivot coordinates. -/
def Reduction.Error (φ : R →+* DualNumber (ResidueField R))
    (v : L → ResidueField R) : Prop :=
  letI _ :=  φ.toAlgebra
  ∀ x : DualNumber (ResidueField R) ⊗[R] M, fst (D.first x) = 1 →
    ∀ j, (D.target.baseChange (DualNumber (ResidueField R))).repr (f.baseChange (DualNumber (ResidueField R)) x) (.inr j) = TrivSqZeroExt.inr (v j)

def Reduction.obstruction :
    Module.Dual (ResidueField R) (CotangentSpace R) →ₗ[ResidueField R] (L → ResidueField R) where
  toFun d j := d ((maximalIdeal R).toCotangent (D.column j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem Reduction.error_obstruction :
    D.Error (tangentMap s hs d) (D.obstruction d) := by
  let _ := (tangentMap s hs d).toAlgebra
  intro x h j
  rw [D.residual]
  change D.first x * tangentMap s hs d (D.column j) = _
  rw [tangent_entry]
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [fst_mul,h,one_mul]; rfl
  · rw [DualNumber.snd_mul,h,fst_inr,mul_zero,add_zero,one_mul]; rfl

variable [Fintype I]

theorem Reduction.firstOrder_iff :
    D.FirstOrderSection (tangentMap s hs d) ↔ D.obstruction d = 0 := by
  let _ := (tangentMap s hs d).toAlgebra
  constructor
  · rintro ⟨x,h,a⟩
    funext j
    have e := D.error_obstruction s hs d x a j
    rw [h,map_zero,Finsupp.zero_apply] at e
    exact congrArg TrivSqZeroExt.snd e.symm
  · intro h
    refine ⟨D.correct 1, (D.correct_in_kernel _).mpr ?_, by rw [D.correct_first]; rfl⟩
    rw [← kernel_column,LinearMap.mem_ker]
    funext j
    change 1 * tangentMap s hs d (D.column j) = 0
    rw [one_mul,tangent_entry]
    exact TrivSqZeroExt.ext rfl (congrFun h j)
end

end
end EPI.Incidence.NormalDirections
