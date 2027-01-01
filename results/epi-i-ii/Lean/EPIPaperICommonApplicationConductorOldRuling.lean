import EPIPaperICommonApplicationOldRulingTest
import EPIPaperIActualOriginalNativeSignedEndpointScalar

/-! Use the native signed conductor on the original nine labels, including negative exceptional powers. The period appears to power minus four. -/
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



open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {F : Type u} [Field F] [CharZero F] {S : Type u} [Field S] [Algebra (LaurentSeries F) S]
attribute [local instance] discreteK discreteK'

attribute [local instance] laurentRank
open scoped Valued
open EPI.Elliptic.MarkedCubic
variable [IsAlgClosed F] [Algebra.IsAlgebraic (LaurentSeries F) S] [IsAlgClosed S]
open TauCeti
variable [Algebra K S]
open WeierstrassCurve
variable {R : Type*} [CommRing R] [IsDomain R]
local notation "inc" => includePS F
local notation "emb" => algebraMap (LaurentSeries F) S
open EPI.Incidence.Coble.FirstNormalNativeConductor
theorem MarkedRows.single_of_conductor {c : A.ThreeLines D} (d : c.Simple)
    {δ : Fin 6 → PowerSeries F} (l : IsUnit (δ 5))
    {B : RawContacts δ R} (p : OldRuling B)
    (m : c.PrimitiveModel S (EPI.Mixed.numbers D).x.toNat (emb ∘ inc ∘ δ))
    (b : Fld →+* F) {z y : F}
    (u : z ≠ 0) (v' : y ≠ 0) (P : p.Section z m.xP m.yP) (Q : p.Marked y m.other)
    (a : z / p.origin = (actualOriginalNativePeriodValue F b) ^ (-4:ℤ))
    (r : p.origin / y = actualOriginalNativePeriodValue F b ^ (adjusted D).1 *
      ∏ i, actualOriginalNativeNodeWeightValue F b i ^ (adjusted D).2 (FastCurve.indexOf i)) :
    A.ByLabel D EPI.Incidence.Coble.FirstNormalNativeConductor.actualOriginalFiniteMarkLabel := by
  refine A.single_of_old d l p m actualOriginalFiniteMarkLabel b u v' P Q ?_ ?_
  · rw [a,actual_original_native_period_value,map_zpow₀,show (-4 : ℤ) = (-2 : ℤ) * (2 : ℕ) by decide,zpow_mul, zpow_natCast]
  · rw [actual_original_native_signed_scalar_readback]
    simpa only [mul_zero,sub_zero] using r

end
end EPI.Incidence.Coble.TwoWeights.Applications
