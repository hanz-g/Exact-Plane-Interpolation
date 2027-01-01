import EPIPaperICommonApplicationRelativePole

/-! Read the two specializations against the actual sections of the one chosen relative pole. -/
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
open EPI.Incidence.Coble.FirstNormalNativeConductor
open EPI.CobleOppositeRuling
open Lift
variable [Algebra (LaurentSeries F) K] [Algebra.IsAlgebraic (LaurentSeries F) K]
    [IsAlgClosed K] {Y₀ : Scheme.{u}}
    {M₀ : InvertibleSheaf Y₀} {π : Y₀ ⟶ Spec (.of (PowerSeries F))}
    {A} (L : A.RelativePole M₀ π)
    {u x y : R} {p : OldJets (K := F) u x y} (r : p.Chart L.δ)
    (P₀ : RationalSection K (traceIdeal A.G A.C.ideal)) {J : A.G.ideal.subscheme.IdealSheafData}
    (Q₀ : RationalSection K J)
    {τ : Γ((scalarLine A.traceLine (conormalBundle A.G.cartier) (A.twistSlow D)
      ((EPI.Mixed.numbers D).x.toNat+1) 1).obj,⊤)}

theorem MarkedRows.RelativePole.single
    (pos : Nonnegative D) (nx : 0 ≤ (EPI.Mixed.numbers D).x)
    {c : A.ThreeLines D} (d : c.Simple)
    (b : Fld →+* F) {U V : BinaryForm F 1} {ξ η : F}
    (h : linearValue U ξ 1 = 0) (k : linearValue V η 1 = 0)
    (poles : EPI.Elliptic.MarkedCubic.Matches b (EPI.Incidence.Coble.canonical-fast)
      (endTerm p.X) (endpoint U))
    (other : EPI.Elliptic.MarkedCubic.Matches b (D+(EPI.Mixed.numbers D).x • fast)
      (endpoint V) (endTerm p.X))
    (sP : OldSpecialization L.q r.ruling (poleNet M₀ L.z L.x L.y) P₀ ξ)
    (sQ : OldSpecialization L.q r.ruling (poleNet M₀ L.z L.x L.y) Q₀ η)
    (nt : τ ≠ 0)
    (zero : Q₀.x (IsLocalRing.closedPoint K) ∉
      (scalarLine A.traceLine (conormalBundle A.G.cartier) (A.twistSlow D)
        ((EPI.Mixed.numbers D).x.toNat+1) 1).obj.nonvanishingLocus τ) :
    A.ByLabel D EPI.Incidence.Coble.FirstNormalNativeConductor.actualOriginalFiniteMarkLabel := by
  obtain ⟨o,w,base⟩ := L.lift
  apply A.single_of_original_marks r L.q M₀ L.z L.x L.y π L.iso o base P₀ Q₀
    pos nx d L.unit b h k poles other L.square.w _ _ _ L.nz L.relation sP sQ nt zero
  · rw [w]
    exact L.hz
  · rw [w]
    exact L.hx
  · rw [w]
    exact L.hy

end
end EPI.Incidence.Coble.TwoWeights.Applications
