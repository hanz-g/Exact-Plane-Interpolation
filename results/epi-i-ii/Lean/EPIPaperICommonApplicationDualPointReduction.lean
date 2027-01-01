import EPIPaperICommonApplicationJetsOfActualCubic

/-! The two infinitesimal points have exactly the labelled tangent points as their reductions, in the original order. -/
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
open SectionCurve (read_fraction parameter parameter_over)
open ProjCoordinates (single standard)
open EPI.Incidence.Coble.PlaneBlowup (ray)
open EPI.Incidence.Coble.Copies (SpecOf)

open EPI.Incidence.Coble.MarkLine (rationalAt valueAt)
open MvPolynomial

open scoped Matrix
open EPI.Elliptic.MarkedCubic (value)

open EPI.Incidence.Marked (FieldOfDefinition point)
open Branch
attribute [local instance] oldProjectiveOver
variable (e : FieldOfDefinition →+* K)

open EPI.Elliptic.MarkedCubic (oldJet)
local notation "inK" => TrivSqZeroExt.inlHom K K

open EPI.Incidence.Coble.SlowContacts (endVector)
local notation "D₂" => DualNumber K
variable [CharZero K]

open EPI.Incidence.Marked (opens)
local notation "B₀" => endVector (point e)


def eraseJet (K : Type u) [Field K] : DualNumber K →+* K :=
  (TrivSqZeroExt.fstHom K K K).toRingHom

omit [CharZero K] in
theorem erase_sample (x : D₂) :
    ofRing (eraseJet K) ≫ binarySample inK x = rationalAt 0 x.fst := by
  have t : (eraseJet K).comp (eval₂Hom inK ![x]) = sample x.fst := by
    ext j
    · change eraseJet K (eval₂Hom inK ![x] (C j)) = Polynomial.eval x.fst (single K (C j))
      rw [eval₂Hom_C,show single K (C j) = Polynomial.C j from (single K).commutes j,
        Polynomial.eval_C]
      rfl
    · fin_cases j
      have m := sample_eval 0 x.fst (MvPolynomial.X 1)
      rw [ProjCoordinates.dehom_X,eval_X] at m
      change sample x.fst (MvPolynomial.X (0:Fin 1)) = x.fst at m
      rw [RingHom.comp_apply,eval₂Hom_X']
      exact m.symm
  rw [sample_map,binarySample,← t,ofRing,ofRing,ofRing,CommRingCat.ofHom_comp,
    Spec.map_comp,Category.assoc]

theorem nodeCoordinate_fst (b : Bool) :
    (nodeCoordinate e b).fst = B₀ b 1 / B₀ b 0 := by
  have u : B₀ b 0 ≠ 0 := by
    rw [← jetFirst_fst]
    exact isUnit_iff_ne_zero.mp (TrivSqZeroExt.isUnit_iff_isUnit_fst.mp (jetFirst_unit e b))
  have k : nodeCoordinate e b * jetFirst e b = jetSecond K b := by
    unfold nodeCoordinate
    rw [mul_comm,← mul_assoc]
    exact (congrArg (fun y : D₂ => y * jetSecond K b) (jetFirst_unit e b).unit.mul_inv).trans
      (one_mul _)
  have v := congrArg TrivSqZeroExt.fst k
  rw [TrivSqZeroExt.fst_mul,jetFirst_fst,jetSecond_fst e] at v
  exact (eq_div_iff u).mpr v

end
end EPI.Incidence.Coble.TwoWeights.Applications
