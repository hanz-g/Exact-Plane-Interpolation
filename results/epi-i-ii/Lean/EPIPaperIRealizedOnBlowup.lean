import EPINormalCurveDimension
import EPIPaperIOrdinarySections

/-! A specified nonzero equation of a one-dimensional marked linear system
realizes its normal obstruction space on the blowup of the ten points.
No separate higher-cohomology or comparison assumptions. -/
namespace EPI.Incidence.Coble.Hartogs
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Marked hiding X
open EPI.ActualNormalConnecting
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open ProjectiveMarks BlowCenter CentreCohomology
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
attribute [local instance] Hartogs.over
universe u
variable {K : Type u} [Field K] {v : Ten → K × K} {a : Div} {f : Bridge.Bin K}

theorem realize_section (e : Function.Injective v) (g : f ∈ sections v a)
    (nz : f ≠ 0) (one : Module.finrank K (sections v a) = 1) :
    ∃ C : Realized K (strict v a), (planeEquiv e a C.section₀).val = f := by
  let d := separate e
  have := integral d
  have := projective (coordinates v)
  let s := (planeEquiv e a).symm ⟨f,g⟩
  have u : planeEquiv e a s = ⟨f,g⟩ := (planeEquiv e a).apply_symm_apply _
  have h : s ≠ 0 := by
    intro z
    rw [z,map_zero] at u
    exact nz (congrArg Subtype.val u.symm)
  have r := (planeEquiv e a).finrank_eq.trans one
  have l := strict_frames d a
  have t := (divisor l h).1
  obtain ⟨j⟩ := normal_iso l h
  have q := CentreCohomology.acyclic d
  exact ⟨⟨l,s,h,r,t,j,rigid_normal K q l r h,toNormal_bijective K q l h j,
    normal_higher K (dimension d).le t l j⟩,congrArg Subtype.val u⟩

theorem realize_equation (e : Function.Injective v) (g : Actual v a f) (one : h0 v a = 1) :
    ∃ C : Realized K (strict v a), (planeEquiv e a C.section₀).val = f :=
  realize_section e g.mem g.nz ((h0_eq g.effective.1).symm.trans one)

end
end EPI.Incidence.Coble.Hartogs
