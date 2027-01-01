import EPIPaperICommonApplicationFiniteOverlapRead

/-! Read the standard affine line chart on the same front overlap -/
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

open EPI.Incidence.Coble.SlowContacts (endVector)


open EPI.Incidence.Marked (opens)

open EPI.ProjNegativeHomogeneousMultiplication EPI.ProjHomogeneousSectionFrame
open EPI.Incidence.Image (vanishAt vanishing wedge)
open EPI.Incidence.Image (linear_vanish)
open MonoidalCategory

open EPI.Incidence.Coble.FirstNormalNativeLine
open HomogeneousLocalization
open EPI.Incidence.Coble.FastCurve (indexOf)
local notation "γ" => markedBinaryGrade K
open EPI.Incidence.Coble.NormalBase
open EPI.Elliptic.MarkedCubic (pair_value_ne plane_value_ne)

open EPI.Incidence.Marked (point_solves contact orbit_eq)
open EPI.Elliptic.MarkedCubic (bridgeValue bridge_values)

open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Coble.FastCurve (ordered_index)
local notation "P" => MvPolynomial (Fin 2) K

local notation "π" => Cusp.spot (point e)
variable (r : Fin 9) (b : Bool)
open EPI.Incidence.Coble.ProjCoordinates
local notation "ψ₁" => (MvPolynomial.eval (π (r,b)))
local notation "c" => (contact (point e) (Image.label (r,b)))
theorem finite_single : ((Polynomial.evalRingHom c).comp
    (single K).toRingHom).comp (ProjCoordinates.dehom K (1 : Fin 2)).toRingHom = ψ₁ := by
  apply MvPolynomial.ringHom_ext
  · intro k
    change Polynomial.eval c (single K (ProjCoordinates.dehom K (1 : Fin 2) (C k))) = ψ₁ (C k)
    rw [eval_C]
    change Polynomial.eval c (single K (ProjCoordinates.dehom K (1 : Fin 2) (algebraMap K P k))) = k
    rw [AlgHom.commutes,AlgEquiv.commutes]
    exact Polynomial.eval_C
  intro k
  change Polynomial.eval c (single K (ProjCoordinates.dehom K (1 : Fin 2) (X k))) = ψ₁ (X k)
  rw [ProjCoordinates.dehom_X,eval_X]
  rcases (show k = 0 ∨ k = 1 by fin_cases k <;> decide) with rfl|rfl
  · rw [single_one,Polynomial.eval_X]; rfl
  · rw [ProjCoordinates.pivot,map_one,Polynomial.eval_one]; rfl

theorem finite_axis_lift :
    ((Polynomial.evalRingHom c).comp (single K).toRingHom).comp (affineRead K 1) =
    Away.lift γ ψ₁ (show IsUnit (ψ₁ (X 1)) by rw [finite_axis]; exact isUnit_one) := by
  let f := ψ₁
  have h := TauCeti.MvPolynomial.adjoin_range_awayXRatio (R:=K) (1 : Fin 2)
  rw [Algebra.adjoin_range_eq_range_aeval,AlgHom.range_eq_top] at h
  ext z
  obtain ⟨t,rfl⟩ := h z
  exact (RingHom.congr_fun ((RingHom.comp_assoc _ _ _).trans
    (congrArg (fun m => ((Polynomial.evalRingHom c).comp (single K).toRingHom).comp m)
      (read_comp K (1 : Fin 2)))) t).trans
        ((RingHom.congr_fun (finite_single e r b) t).trans
          (RingHom.congr_fun (f.lift_comp_aeval_awayXRatio 1 (finite_axis e r b)) t).symm)

end
end EPI.Incidence.Coble.TwoWeights.Applications
