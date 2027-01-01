import EPIPaperICommonApplicationHomogeneousSample

/-! Both old tangent directions have invertible first coordinate, also on the actual doubled points. -/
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
local notation "ε₀" => (DualNumber.eps : DualNumber K)
local notation "inK" => TrivSqZeroExt.inlHom K K

open EPI.Incidence.Coble.SlowContacts (endVector)
local notation "D₂" => DualNumber K



def jetFirst (e : FieldOfDefinition →+* K) (b : Bool) : D₂ :=
  inK (point e 4) * (if b then 1 else ε₀) +
    inK (16 : K) * (if b then ε₀ else 1)

def jetSecond (K : Type u) [Field K] (b : Bool) : DualNumber K :=
  if b then DualNumber.eps else 1

theorem jetFirst_fst (b : Bool) : (jetFirst e b).fst = endVector (point e) b 0 := by
  cases b <;> simp [jetFirst,endVector]

theorem jetSecond_fst (b : Bool) : (jetSecond K b).fst = endVector (point e) b 1 := by
  cases b <;> simp [jetSecond,endVector]

variable [CharZero K]

theorem jetFirst_unit (b : Bool) : IsUnit (jetFirst e b) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst,jetFirst_fst,isUnit_iff_ne_zero]
  cases b
  · norm_num [endVector]
  · exact (Marked.opens e).top

def nodeCoordinate (e : FieldOfDefinition →+* K) (b : Bool) :=
  ((jetFirst_unit e b).unit⁻¹).val * jetSecond K b

end
end EPI.Incidence.Coble.TwoWeights.Applications
