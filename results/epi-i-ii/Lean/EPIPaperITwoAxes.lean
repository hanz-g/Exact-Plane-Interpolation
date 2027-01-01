import EPIPaperITwoStandardNode

/-! The two transverse axes are nonzero and their product is zero. -/
namespace EPI.Incidence.Coble.TwoBranches
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked (FieldOfDefinition)
open Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {n : ℕ}
open MvPolynomial
variable {R : Type u} [CommRing R]

def parameter (K : Type u) [Field K] : Disk K :=
  algebraMap (Aff K) (Disk K) (MvPolynomial.X 0)

@[simp] theorem parameter_zero (K : Type u) [Field K] : residue0 K (parameter K) = 0 := by
  simp [parameter]

theorem parameter_ne (K : Type u) [Field K] : parameter K ≠ 0 :=
  (map_ne_zero_iff _ (IsLocalization.injective (Disk K)
    (origin K).primeCompl_le_nonZeroDivisors)).mpr (X_ne_zero 0)

def left_axis (K : Type u) [Field K] : Node K :=
  ⟨(parameter K,0),(parameter_zero K).trans (map_zero _).symm⟩

def right_axis (K : Type u) [Field K] : Node K :=
  ⟨(0,parameter K),(map_zero _).trans (parameter_zero K).symm⟩

theorem axes (K : Type u) [Field K] :
    left_axis K ≠ 0 ∧ right_axis K ≠ 0 ∧ left_axis K * right_axis K = 0 := by
  refine ⟨fun e => parameter_ne K (congrArg (fun x : Node K => x.val.1) e),
    fun e => parameter_ne K (congrArg (fun x : Node K => x.val.2) e),?_⟩
  exact Subtype.ext (Prod.ext (mul_zero _) (zero_mul _))

theorem not_domain (K : Type u) [Field K] : ¬ IsDomain (Node K) := by
  intro h
  obtain ⟨a,b,c⟩ := axes K
  exact mul_ne_zero a b c

end
end EPI.Incidence.Coble.TwoBranches
