import EPIReadStrictPolynomial

/-! H⁰ of the actual marked blowup, with an explicit section-to-equation map. -/
namespace EPI.Incidence.Coble.Hartogs
open AlgebraicGeometry CategoryTheory Opposite
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProjectiveFormsFatPointJets
open ProjectiveMarks BlowCenter BlowBase AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Marked hiding X
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open Bridge Seam Transverse EPI.Incidence.Coble.Normal Smoothing MarkedSlice
open MonoidalCategory
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
attribute [local instance] over
variable {K : Type u} [Field K] {v : Ten → K × K}
variable (e : Function.Injective v) (a : Div)

theorem separate (e : Function.Injective v) : Separated (coordinates v) := by
  intro j k h
  by_cases x : (v k).1 = (v j).1
  · have y : (v k).2 ≠ (v j).2 := fun y => h (e (Prod.ext x y).symm)
    exact ⟨1,isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr y)⟩
  · exact ⟨0,isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr x)⟩

def planeRead : Γ(strict v a,⊤) →ₗ[K] sections v a :=
  (((BoundedPlane K a.1.toNat).subtype).comp (polynomial (separate e) a)).codRestrict _
    (fun s => mem_sections.mpr
      ⟨(MvPolynomial.mem_restrictTotalDegree _ _ _).mp ((polynomial (separate e) a) s).property,
        Smoothing.tests_iff.mp (polynomial_tests (separate e) a s)⟩)

def planeEquiv : Γ(strict v a,⊤) ≃ₗ[K] sections v a :=
  LinearEquiv.ofBijective (planeRead e a) (by
    constructor
    · intro s t h
      exact polynomial_inj (separate e) a (Subtype.ext (congrArg (fun y : sections v a => y.val) h))
    · intro F
      obtain ⟨s,u⟩ := polynomial_onto (separate e) a
        ⟨F.val,(MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (mem_sections.mp F.property).1⟩
        (Smoothing.tests_zero F.property)
      exact ⟨s,Subtype.ext (congrArg (fun y : BoundedPlane K a.1.toNat => y.val) u)⟩)

theorem planeEquiv_eq (s : Γ(strict v a,⊤)) (F : planeGrading K a.1.toNat) :
    (planeEquiv e a s).val = value F ↔
      (forget v a).app ⊤ s = raised (coordinates v) F :=
  Subtype.val_injective.eq_iff.trans (polynomial_eq (separate e) a s F)

end
end EPI.Incidence.Coble.Hartogs
