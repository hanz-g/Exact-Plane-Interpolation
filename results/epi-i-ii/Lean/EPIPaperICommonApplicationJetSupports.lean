import EPIPaperICommonApplicationDualPointReduction

/-! Both infinitesimal tests are supported at the prescribed nodes on the old component, with their scheme maps unchanged. -/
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
local notation "D₂" => DualNumber K
variable [CharZero K]

open EPI.Incidence.Marked (opens)
local notation "N₀" => OldNodes.tangentPoint (SlowContacts.separated (opens e))
local notation "B₀" => endVector (point e)


theorem nodeJet_reduces (b : Bool) : ofRing (eraseJet K) ≫ nodeJet e b = N₀ b := by
  rw [nodeJet,erase_sample,nodeCoordinate_fst]
  symm
  apply OldNodes.section_eq ((OldNodes.tangent_cut (SlowContacts.separated (opens e))).ground b)
    (MarkLine.rational_base 0 _)
  have t : B₀ b 0 ≠ 0 := by
    rw [← jetFirst_fst]
    exact isUnit_iff_ne_zero.mp (TrivSqZeroExt.isUnit_iff_isUnit_fst.mp (jetFirst_unit e b))
  rw [OldNodes.tangent_ideal,MarkLine.section_ideal 0 t]
  rfl

omit [CharZero K] in
theorem jet_unique_point (v : SpecOf D₂) :
    ofRing (eraseJet K) (IsLocalRing.closedPoint K) = v := by
  apply PrimeSpectrum.ext
  ext a
  change eraseJet K a ∈ (IsLocalRing.closedPoint K).asIdeal ↔ a ∈ v.asIdeal
  have h : (IsLocalRing.closedPoint K).asIdeal = ⊥ := IsLocalRing.maximalIdeal_eq_bot
  rw [h,Ideal.mem_bot]
  constructor
  · intro n
    have z : a*a = 0 := by
      change a.fst = 0 at n
      ext <;> simp [n]
    exact (v.isPrime.mem_or_mem (z.symm ▸ v.asIdeal.zero_mem)).elim id id
  · intro n
    by_contra p
    exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ n
      (TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr p)))

end
end EPI.Incidence.Coble.TwoWeights.Applications
