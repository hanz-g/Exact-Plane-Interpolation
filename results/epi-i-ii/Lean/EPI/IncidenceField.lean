import EPI.IncidenceUnits
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! A single number field for all coefficients and branches, together with its chosen p-adic realization. -/
namespace EPI.Incidence
noncomputable section
set_option autoImplicit false
open Finset Matrix

open EPI.Period

variable {ι L : Type*} [Field L] [Fintype ι] [DecidableEq ι]
  {F : Equations ι} {x : ι → L} (K : Type*) [Field K] [Algebra K L]

theorem isolated_finite (v : value F x = 0) (d : IsUnit (slope F x x).det) :
    Module.Finite K (coordField K x) := by
  let : Algebra.EssFiniteType K (coordField K x) := IntermediateField.essFiniteType_iff.mpr
    (IntermediateField.fg_adjoin_of_finite (Set.finite_range x))
  let := separable K v d
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

namespace Marked

abbrev A := AlgebraicClosure ℚ_[13]
abbrev incl := algebraMap ℚ_[13] A
def base : ℤ_[13] →+* A := incl.comp PadicInt.Coe.ringHom

theorem realizes : ∃ f : O →+* A, ∀ a : ℤ_[13], f ⟨a,0⟩ = base a := by
  obtain ⟨u,t⟩ := IsAlgClosed.exists_pow_nat_eq (2 : A) (by decide : 0 < 2)
  have e : u*u = (2 : ℚ_[13]) • (1 : A) + (0 : ℚ_[13]) • u := by
    rw [← sq,t,zero_smul,add_zero,Algebra.smul_def,map_ofNat,mul_one]
  let f : Quad ℚ_[13] →ₐ[ℚ_[13]] A := QuadraticAlgebra.lift ⟨u,e⟩
  refine ⟨f.toRingHom.comp (change PadicInt.Coe.ringHom),fun a => ?_⟩
  change f (change PadicInt.Coe.ringHom ⟨a,0⟩) = _
  have q : change PadicInt.Coe.ringHom (⟨a,0⟩ : O) =
      algebraMap ℚ_[13] (Quad ℚ_[13]) (a : ℚ_[13]) :=
    QuadraticAlgebra.ext rfl (map_zero PadicInt.Coe.ringHom)
  rw [q,f.commutes]
  rfl

def realize := Classical.choose realizes

def localPoint : Point A := realize ∘ solution

theorem local_solves : value system localPoint = 0 := solution_map solves realize

theorem local_unit : IsUnit (jac localPoint).det := det_unit_map jac_unit realize

theorem coeff_realization (i : Fin 11) : localPoint (i.castAdd 22) = base (coeff i) := by
  change realize (solution (i.castAdd 22)) = _
  rw [descends]
  exact Classical.choose_spec realizes _

abbrev FieldOfDefinition := coordField ℚ localPoint

instance field_number : NumberField FieldOfDefinition := by
  let : Module.Finite ℚ FieldOfDefinition := isolated_finite ℚ local_solves local_unit
  exact NumberField.of_module_finite ℚ _

abbrev loc := algebraMap FieldOfDefinition A

def modelPoint : Point FieldOfDefinition := restricted ℚ localPoint

theorem loc_model : loc ∘ modelPoint = localPoint := rfl

theorem model_solves : value system modelPoint = 0 := restricted_solves ℚ local_solves

theorem model_unit : IsUnit (jac modelPoint).det := restricted_unit ℚ local_unit

def periodOf {S : Type*} [Field S] (z : Point S) := z 0 / 8

theorem loc_period : loc (periodOf modelPoint) = incl w := by
  rw [periodOf,map_div₀,map_ofNat,w_formula,map_div₀,map_ofNat]
  exact congrArg (· / (8 : A)) (coeff_realization 0)

end Marked

end
end EPI.Incidence
