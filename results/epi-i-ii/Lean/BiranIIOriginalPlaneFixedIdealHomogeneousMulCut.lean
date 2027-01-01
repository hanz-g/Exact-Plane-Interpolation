import BiranIIOriginalPlaneFixedIdealHomogeneousMulStable
import BiranIIOriginalPlaneDegreeOneMultiplierOffZero

/-! The reverse native cut for the SAME actual fixed ideal and
literal chosen degree-one multiplier. Its closed trace square and
forward stability are independently checked in the previous module;
the exact native off-zero pullback isomorphism proves the converse. -/
namespace BiranII.OriginalPlaneFixedIdealHomogeneous
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open EPIPaperI.CriticalProjectiveX0WeightFrame
open BiranII.NativeClosedLineDiagram
open BiranII.OriginalPlaneDegreeOneMultiplier
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_original_plane_fixed_ideal_mul_cut
    (k : Type u) [Field k] (K : (Proj (planeGrading k)).IdealSheafData)
    (d : ℕ) (l : planeGrading k 1) (f : planeGrading k d)
    (hSupport : (K.support : Set (Proj (planeGrading k))) ⊆
      Proj.basicOpen (planeGrading k) l.val) :
    (⟨f.val*l.val,SetLike.mul_mem_graded f.property l.property⟩ : planeGrading k (d+1)) ∈
      originalPlaneFixedIdealForms k K (d+1) ↔ f ∈ originalPlaneFixedIdealForms k K d := by
  refine ⟨?_,actual_original_plane_fixed_ideal_mul_stable k K d l f⟩
  intro hProd
  rw [actual_original_plane_fixed_ideal_mem_forms] at hProd ⊢
  let i := K.subschemeι
  let μ := originalPlaneDegreeOneMul k (d : ℤ) l
  have hRange : Set.range i ⊆
      (Proj.basicOpen (planeGrading k) l.val : Set (Proj (planeGrading k))) := by
    change Set.range K.subschemeι ⊆ _
    rw [Scheme.IdealSheafData.range_subschemeι]
    exact hSupport
  let _ : IsIso ((pullback i).map μ) :=
    actual_original_plane_degree_one_mul_pullback_isIso k (d : ℤ) l i hRange
  let ψ := (pushforward i).map ((pullback i).map μ)
  have hψ : IsIso ψ := Functor.map_isIso _ _
  let _ : IsIso (ψ.app ⊤) := Scheme.Modules.Hom.isIso_iff_isIso_app.mp hψ ⊤
  apply (ConcreteCategory.bijective_of_isIso (ψ.app ⊤)).injective
  rw [map_zero]
  have h := actual_original_plane_fixed_ideal_mul_trace_square k K d l f
  exact h.symm.trans hProd

end
end BiranII.OriginalPlaneFixedIdealHomogeneous
