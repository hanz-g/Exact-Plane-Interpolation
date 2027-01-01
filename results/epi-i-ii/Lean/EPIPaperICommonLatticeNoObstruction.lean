import EPIPaperICommonLatticeSignedEuler

/-! Untwisting the common ample translation gives vanishing of H² even for an empty system. -/
namespace EPI.Incidence.Coble.TwoWeights.Lattice
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Marked hiding X
open BiranII EPIShared.ActualAtSitesMatrix
open EPI.Incidence.Coble.Normal Cusp
variable {A B D : Div}

open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIOneMarkedRees
open ProjectiveMarks BlowCenter CentreCohomology Hartogs
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open scoped AlgebraicGeometry
attribute [local instance] Hartogs.over
universe u
variable {K : Type u} [Field K] {v : Ten → K × K} (i : Function.Injective v)
open BlowBase
open EPI.Incidence.Coble.SectionCurve (total Oplus strictClass)
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_toInvertibleSheaf_mul)
open TauCeti.AlgebraicGeometry.Chow
attribute [local instance] MvPolynomial.gradedAlgebra

include i in
theorem strict_euler (D : Div) :
    eulerCharBelow K (Surface (coordinates v)) (strict v D) 3 = euler D⁺ := by
  have h := chi_signed i D⁺
  rw [chi,← strict_positive,← marked_class] at h
  exact (LineBundleClass.eulerCharBelow_mk K (markedLine (separate i) D) 3).symm.trans h

theorem whole_euler (D : Div) :
    eulerCharBelow K (general v) (whole i D).obj 3 = euler D := by
  have h := chi_signed i D
  rw [chi,← whole_class] at h
  exact (LineBundleClass.eulerCharBelow_mk K (whole i D) 3).symm.trans h

theorem cohomology_zero {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [IsProper (X ↘ Spec (.of K))] (L : InvertibleSheaf X)
    (e : Module.finrank K (Cohomology L.obj 2) = 0) :
    Subsingleton (Cohomology L.obj 2) := by
  have := finite_cohomology_of_isProper K L.obj 2
  exact (Module.finrank_eq_zero_iff_of_free K _).mp e

include i in
theorem second_zero (p : Nonnegative D) :
    Subsingleton (Cohomology (strict v D) 2) := by
  have := projective (coordinates v)
  have k := coker_rank v D p.1
  rw [h0_eq p.1] at k
  obtain ⟨j⟩ := surface_coker i D
  have t := strict_euler i D
  rw [show 3 = 2+1 by rfl,eulerCharBelow_succ,eulerCharBelow_two,
    finrank_cohomology_zero_eq_finrank_globalSections,(planeEquiv i D).finrank_eq,
    j.finrank_eq,posPart_eq_self.mpr (show 0 ≤ D from p),count p] at t
  apply cohomology_zero (K:=K) (markedLine (separate i) D)
  change Module.finrank K (Cohomology (strict v D) 2) = 0
  norm_num at t
  omega

end
end EPI.Incidence.Coble.TwoWeights.Lattice
