import EPIPaperICommonApplicationNativeBinaryChart

/-! Every actual marked linear cut has the native negative unit twist as its ideal, for all field-valued coordinates. -/
namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open TauCeti.AlgebraicGeometry.LineBundleClass
open EPI.Incidence.Coble.ProjCoordinates (space graded lin inclusion dehom affineRead)
open EPI.Incidence.Coble.SectionCurve (form twist patch fraction)
open EPI.Incidence.Coble.PlaneBase (ofRing)
open EPI.CobleOppositeRuling
open Proj.twistingSheaf BinaryFrame
open EPI.Incidence.Coble.FirstNormalNativeConductor
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 2100] Field.toCommRing
universe u
variable {K : Type u} [Field K] {d : ℕ}


open EPI.Incidence.Image
open EPI.Incidence.Marked
theorem old_twist_zpow (K : Type u) [Field K] (n : ℤ) :
    mk (oldTwist K n) = mk (oldTwist K 1) ^ n :=
  Proj.lineBundleClass_twistingSheaf_eq_zpow (𝒜:=graded K 1)
    (fun i : ULift.{u} (Fin (1+1)) => MvPolynomial.X i.down) (fun i => lin K i.down) (binary_cover K) n

theorem twist_linear_ideal {w : Fin 2 → K} (p : w 1 ≠ 0)
    (d : (MarkLine.linear w).IsEffectiveCartier) :
    mk d.toInvertibleSheaf = (mk (oldTwist K 1))⁻¹ := by
  have nz : vanishAt w ≠ 0 := by
    intro z
    have h := vanishing w ![1,0]
    exact p (by simpa [z,wedge] using h.symm)
  obtain ⟨f,_⟩ := actual_original_first_binary_homogeneous_ideal_is_negative_twist K (linear_vanish w) nz
  rw [← zpow_neg_one,← old_twist_zpow,mk_eq_mk_iff]
  exact ⟨f.symm⟩

end
end EPI.Incidence.Coble.TwoWeights.Applications
