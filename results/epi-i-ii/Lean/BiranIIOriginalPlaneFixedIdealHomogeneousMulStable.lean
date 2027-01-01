import BiranIIOriginalPlaneFixedIdealHomogeneousHZero
import BiranIIOriginalPlaneDegreeOneMultiplier

/-! The native homogeneous kernel of the SAME fixed ideal on the
original plane is stable under the exact actual homogeneous linear
multiplier. The closed trace square is exported independently of
the chart isomorphism needed by the reverse cut. -/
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

theorem actual_original_plane_fixed_ideal_mul_trace_square
    (k : Type u) [Field k] (K : (Proj (planeGrading k)).IdealSheafData)
    (d : ℕ) (l : planeGrading k 1) (f : planeGrading k d) :
    let i := K.subschemeι
    let Q := Proj.twistingSheaf (planeGrading k) (d : ℤ)
    let Q' := Proj.twistingSheaf (planeGrading k) ((d+1 : ℕ) : ℤ)
    let μ := originalPlaneDegreeOneMul k (d : ℤ) l
    (nativePushPullLineUnit i Q').app ⊤
      (Proj.toTwistingSheaf (planeGrading k) (rfl : ((d+1 : ℕ) : ℤ) = (d+1 : ℕ)) ⊤
        (⟨f.val*l.val,SetLike.mul_mem_graded f.property l.property⟩ : planeGrading k (d+1))) =
      ((pushforward i).map ((pullback i).map μ)).app ⊤
        ((nativePushPullLineUnit i Q).app ⊤
          (Proj.toTwistingSheaf (planeGrading k) (rfl : (d : ℤ) = d) ⊤ f)) := by
  intro i Q Q' μ
  let s : Γ(Q,⊤) := Proj.toTwistingSheaf (planeGrading k) (rfl : (d : ℤ) = d) ⊤ f
  have hNat : μ ≫ nativePushPullLineUnit i Q' =
      nativePushPullLineUnit i Q ≫ (pushforward i).map ((pullback i).map μ) :=
    (pullbackPushforwardAdjunction i).unit.naturality μ
  have h := congrArg (fun r : Q ⟶ nativePushPullLine i Q' => r.app ⊤ s) hNat
  rw [Scheme.Modules.Hom.comp_app,ConcreteCategory.comp_apply,
    Scheme.Modules.Hom.comp_app,ConcreteCategory.comp_apply] at h
  change (nativePushPullLineUnit i Q').app ⊤
      ((originalPlaneDegreeOneMul k (d : ℤ) l).app ⊤
        (Proj.toTwistingSheaf (planeGrading k) (rfl : (d : ℤ) = d) ⊤ f)) = _ at h
  rw [actual_original_plane_degree_one_mul_homogeneous] at h
  exact h

theorem actual_original_plane_fixed_ideal_mul_stable
    (k : Type u) [Field k] (K : (Proj (planeGrading k)).IdealSheafData)
    (d : ℕ) (l : planeGrading k 1) (f : planeGrading k d)
    (hf : f ∈ originalPlaneFixedIdealForms k K d) :
    (⟨f.val*l.val,SetLike.mul_mem_graded f.property l.property⟩ : planeGrading k (d+1)) ∈
      originalPlaneFixedIdealForms k K (d+1) := by
  rw [actual_original_plane_fixed_ideal_mem_forms] at hf ⊢
  have h := actual_original_plane_fixed_ideal_mul_trace_square k K d l f
  exact h.trans (by rw [hf,map_zero])

end
end BiranII.OriginalPlaneFixedIdealHomogeneous
