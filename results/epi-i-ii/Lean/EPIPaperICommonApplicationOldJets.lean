import EPIEllipticMarkedCubicTransportOldValues
import EPIPaperICommonApplicationOldSeam

/-! A primitive line system, two length-two restrictions of the centered old cubics and the two signed frame comparisons suffice. Only the zeros of the two other degree-one sections are used. -/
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
open EPI.CobleOppositeRuling
theorem MarkedRows.single_of_old_jets {c : A.ThreeLines D} (d : c.Simple)
    {δ : Fin 6 → PowerSeries F} (l : IsUnit (δ 5))
    {u x y : R} {p : OldJets (K := F) u x y} (r : p.Chart δ)
    (m : c.PrimitiveModel S (EPI.Mixed.numbers D).x.toNat (emb ∘ inc ∘ δ))
    (b : Fld →+* F) {U V : BinaryForm F 1} {z t : F}
    (h : linearValue U z 1 = 0) (k : linearValue V t 1 = 0)
    (P : r.ruling.Section z m.xP m.yP) (Q : r.ruling.Marked t m.other)
    (poles : EPI.Elliptic.MarkedCubic.Matches b (EPI.Incidence.Coble.canonical-fast)
      (endTerm p.X) (endpoint U))
    (other : EPI.Elliptic.MarkedCubic.Matches b (D+(EPI.Mixed.numbers D).x • fast)
      (endpoint V) (endTerm p.X)) :
    A.ByLabel D EPI.Incidence.Coble.FirstNormalNativeConductor.actualOriginalFiniteMarkLabel := by
  have hU (i : Bool) := (poles.nonzero i).mp (p.horizontal i)
  have hV (i : Bool) := (other.nonzero i).mpr (p.horizontal i)
  rw [root_of_linear h (hU true)] at P
  rw [root_of_linear k (hV true)] at Q
  exact A.single_of_ends d l r.ruling m b p.horizontal hU hV p.own_root P Q poles other

end
end EPI.Incidence.Coble.TwoWeights.Applications
