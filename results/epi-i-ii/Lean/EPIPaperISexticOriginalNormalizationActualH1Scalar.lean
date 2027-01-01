import EPIPaperISexticOriginalNormalizationConnectingScalarReadback
import EPIPaperISexticOriginalNormalizationActualGlobalPrincipalParts
import EPIPaperISexticOriginalAbsoluteNormalizationDefectGlobalDimension

/-! Define the scalar action on the actual H¹ by acting on the actual
structure sheaf. The verified connecting isomorphism proves the module
axioms for that action and is linear, rather than defining the action
by transport along an arbitrary additive equivalence. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open scoped AlgebraicGeometry EPIPaperISexticProj.OriginalNormalizationDefectGlobalActions

namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]

def originalNormalizationStructureH1Scalar (a : K) :
    OriginalNormalizationStructureH1 K →+ OriginalNormalizationStructureH1 K :=
  Sheaf.H.map (originalNormalizationAdditiveSequenceScalar K a).τ₁ 1

variable [CharZero K] [IsAlgClosed K]

set_option backward.isDefEq.respectTransparency false in
private theorem originalNormalizationActualDefectToH1_scalar
    (a : K) (z : OriginalNormalizationDefectGlobalSections K) :
    originalNormalizationActualAdditiveDefectToH1 K (a • z) =
      originalNormalizationStructureH1Scalar K a (originalNormalizationActualAdditiveDefectToH1 K z) := by
  change originalNormalizationActualConnectingFromSections K (a • z) =
    originalNormalizationStructureH1Scalar K a (originalNormalizationActualConnectingFromSections K z)
  exact originalNormalizationConnectingFromSections_scalar_readback K a z

/-- The coefficient action is induced from the original sheaf endomorphisms. -/
@[instance_reducible]
def originalNormalizationStructureH1Module : Module K (OriginalNormalizationStructureH1 K) := by
  let e := originalNormalizationActualAdditiveDefectToH1 K
  let s (a : K) := originalNormalizationStructureH1Scalar K a
  have h (a : K) (z : OriginalNormalizationDefectGlobalSections K) :
      e (a • z) = s a (e z) := originalNormalizationActualDefectToH1_scalar K a z
  exact
    { smul := fun a x => s a x
      one_smul := by
        intro x
        obtain ⟨z, rfl⟩ := e.surjective x
        exact (h 1 z).symm.trans (congrArg e (one_smul K z))
      mul_smul := by
        intro a b x
        obtain ⟨z, rfl⟩ := e.surjective x
        exact (h (a * b) z).symm.trans ((congrArg e (mul_smul a b z)).trans
          ((h a (b • z)).trans (congrArg (s a) (h b z))))
      smul_zero := fun a => (s a).map_zero
      smul_add := fun a x y => (s a).map_add x y
      add_smul := by
        intro a b x
        obtain ⟨z, rfl⟩ := e.surjective x
        exact (h (a + b) z).symm.trans ((congrArg e (add_smul a b z)).trans
          ((e.map_add _ _).trans (congrArg₂ (· + ·) (h a z) (h b z))))
      zero_smul := by
        intro x
        obtain ⟨z, rfl⟩ := e.surjective x
        exact (h 0 z).symm.trans ((congrArg e (zero_smul K z)).trans e.map_zero) }

namespace OriginalNormalizationStructureH1Actions
scoped instance : Module K (OriginalNormalizationStructureH1 K) :=
  originalNormalizationStructureH1Module K
end OriginalNormalizationStructureH1Actions

open scoped OriginalNormalizationStructureH1Actions

theorem originalNormalizationStructureH1_smul_eq
    (a : K) (z : OriginalNormalizationStructureH1 K) :
    a • z = Sheaf.H.map (originalNormalizationAdditiveSequenceScalar K a).τ₁ 1 z := rfl

def originalNormalizationActualDefectToH1Linear :
    OriginalNormalizationDefectGlobalSections K ≃ₗ[K] OriginalNormalizationStructureH1 K :=
  { __ := originalNormalizationActualAdditiveDefectToH1 K
    map_smul' := originalNormalizationActualDefectToH1_scalar K }

theorem originalNormalizationStructureH1_finrank :
    Module.finrank K (OriginalNormalizationStructureH1 K) = 10 :=
  (originalNormalizationActualDefectToH1Linear K).finrank_eq.symm.trans
    (originalNormalizationDefectGlobalSections_finrank K)

end EPIPaperISexticProj
