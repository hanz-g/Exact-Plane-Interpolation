import EPIPaperICommonApplicationRelativePole

/-! Identify the two fraction fields of the power series ring without changing either residue parameter or the original algebraic closure. -/
namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Marked hiding X
open Copies (SpecOf)
open ProjectiveMarks BlowCenter IntegralFiber SmoothingWithArcs
open Scheme.IdealSheafData
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix Bridge Hartogs
open EPI.PolynomialJet EPI.Incidence.Coble.Normal Transverse Cusp
open EPI.ActualNormalConnecting
attribute [local instance] Hartogs.over overClosed
attribute [local instance 2100] Field.toCommRing
universe u
variable {K : Type u} [Field K] {v : Ten → K × K} {f s : Bin K}
open EPI.Mixed EPI.Elliptic EPI.Directional ShortContact
open Filter Topology BiranII BinaryFrame Module
open Disk Branch CentralJets
attribute [local instance] BinaryFrame.row_coherent
variable {C : Realized K (strict v fast)} {G : Realized K (strict v slow)}
  {X : Actual v fast f} {Y : Actual v slow s}
  {i : Function.Injective v} {D : Div} {P : Powers} {z : ℚ} {m : ℝ}
variable (A : MarkedRows v f s)

open EPI.Elliptic.Binary EPI.MovingZero
open FastCurve Smoothing Seam MarkedSlice IntegralSpecialization
open EPI.Incidence.Image

open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry

open EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open EPI.Elliptic.Scalar TopologicalSpace
variable {a : ℤ} {n : ℕ} {w : ℝ}
open ActualSecondGeometry
open ModifiedCentre (gentleStrict)
open Thickness (baseMap diskMap SmoothingData)
open CurveEuler (curveMap)
open SpecialUnion (oldIdeal gentleJoin)
open SectionCurve (SamePair)
open EPI.ActualNormalConnecting (conormalBundle)
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff)
open scoped LaurentSeries
open EPI.Elliptic.MarkedCubic

open EPI.Incidence.Coble.Normal
variable (F : Type*) [Field F]
local notation "T₀" => LaurentSeries F

def laurentIso : T₀ ≃ₐ[PowerSeries F] Laurent F :=
  IsLocalization.algEquiv (nonZeroDivisors (PowerSeries F)) (LaurentSeries F) (Laurent F)

abbrev baseLaurent : Algebra T₀ (Laurent F) :=
  (laurentIso F).toAlgHom.toRingHom.toAlgebra

attribute [local instance] baseLaurent

theorem same_generic : genericMap F = genericScalars F (Geometric F) := by
  ext1 x
  exact congrArg (algebraMap (Laurent F) (Geometric F)) ((laurentIso F).commutes x).symm

theorem geometricAlgebraic : Algebra.IsAlgebraic T₀ (Geometric F) := by
  have : Algebra.IsAlgebraic T₀ (Laurent F) := by
    constructor
    intro x
    obtain ⟨y,rfl⟩ := (laurentIso F).surjective x
    exact isAlgebraic_algebraMap (A:=Laurent F) y
  exact Algebra.IsAlgebraic.trans _ (Laurent F) _

end
end EPI.Incidence.Coble.TwoWeights.Applications
