import EPIPlaneSectionLinear

/-! Linear recovery of the plane polynomial of a section over any base. -/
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
variable {R : Type u} [CommRing R] {W : Ten → Fin 2 → R} {b : Ten → R × R}

attribute [local instance] over
variable (d : Separated (coordinates b)) (a : Div)

def polynomial :
    Γ(strict b a,⊤) →ₗ[R] BoundedPlane R a.1.toNat :=
  (homogeneousChartEquiv R a.1.toNat).toLinearMap.comp
    ((raiseEquiv d _).symm.toLinearMap.comp (forgetLinear b a))

theorem polynomial_inj : Function.Injective (polynomial d a) :=
  (homogeneousChartEquiv R _).injective.comp
    ((raiseEquiv d _).symm.injective.comp (forget_inj d a))

theorem polynomial_eq (s : Γ(strict b a,⊤)) (F : planeGrading R a.1.toNat) :
    polynomial d a s = homogeneousChartEquiv R _ F ↔
      (forget b a).app ⊤ s = raised (coordinates b) F := by
  change homogeneousChartEquiv R _ ((raiseEquiv d _).symm _) = _ ↔ _
  rw [(homogeneousChartEquiv R _).injective.eq_iff,LinearEquiv.symm_apply_eq]
  rfl

theorem polynomial_tests (s : Γ(strict b a,⊤)) :
    Smoothing.tests a b (polynomial d a s).val = 0 := by
  obtain ⟨F,r⟩ := (homogeneousChartEquiv R a.1.toNat).surjective (polynomial d a s)
  have h := forget_vanish d (fun _ => 0) s
  rw [(polynomial_eq d a s F).mp r.symm,vanish_iff] at h
  rw [← r]
  exact h

theorem polynomial_onto (P : BoundedPlane R a.1.toNat) (h : Smoothing.tests a b P.val = 0) :
    ∃ s, polynomial d a s = P := by
  obtain ⟨F,rfl⟩ := (homogeneousChartEquiv R a.1.toNat).surjective P
  have q := (vanish_iff a d (fun _ => 0) F).mpr h
  obtain ⟨s,u,_⟩ := (image_iff d _ _).mp q
  exact ⟨s,(polynomial_eq d a s F).mpr u⟩

end
end EPI.Incidence.Coble.Hartogs
