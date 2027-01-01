import EPIPaperICommonLatticeTranslate

/-! Only use normal cohomology where a nonzero section actually exists. -/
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

include i in
theorem strict_higher (h : Effective v D) (n : ℕ) :
    Subsingleton (Cohomology (strict v D) (n+2)) := by
  obtain ⟨_,f,u,w⟩ := h
  let d := separate i
  have := integral d
  have := projective (coordinates v)
  let s := (planeEquiv i D).symm ⟨f,u⟩
  have nz : s ≠ 0 := by
    intro z
    have m : planeEquiv i D s = ⟨f,u⟩ := (planeEquiv i D).apply_symm_apply _
    rw [z,map_zero] at m
    exact w (congrArg Subtype.val m.symm)
  have r := strict_frames d D
  obtain ⟨e⟩ := normal_iso r nz
  have := normal_higher K (dimension d).le (EPI.ActualNormalConnecting.divisor r nz).1 r e n
  exact (toNormal_bijective K (CentreCohomology.acyclic d) r nz e (n+1)).injective.subsingleton

include i in
theorem effective_euler (p : Nonnegative D) (h : Effective v D) :
    eulerCharBelow K (Surface (coordinates v)) (strict v D) 3 = euler D := by
  have : Subsingleton (Cohomology (strict v D) 2) := strict_higher i h 0
  have := projective (coordinates v)
  have k := coker_rank v D p.1
  rw [h0_eq p.1] at k
  obtain ⟨j⟩ := surface_coker i D
  rw [show 3 = 2+1 by rfl,eulerCharBelow_succ,Module.finrank_zero_of_subsingleton,
    Nat.cast_zero,mul_zero,add_zero,eulerCharBelow_two,
    finrank_cohomology_zero_eq_finrank_globalSections,(planeEquiv i D).finrank_eq,
    j.finrank_eq,count p]
  omega

end
end EPI.Incidence.Coble.TwoWeights.Lattice
