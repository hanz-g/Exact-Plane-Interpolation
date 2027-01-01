import EPIPaperICommonApplicationOldSeam

/-! Recover all three marked parameters from zeros of actual degree-one forms satisfying the two seam equations. This allows independent scalings of the sections. -/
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
theorem MarkedRows.single_of_old_sections {c : A.ThreeLines D} (d : c.Simple)
    {δ : Fin 6 → PowerSeries F} (l : IsUnit (δ 5))
    {B : RawContacts δ R} (p : OldRuling B)
    (m : c.PrimitiveModel S (EPI.Mixed.numbers D).x.toNat (emb ∘ inc ∘ δ))
    (b : Fld →+* F) {vO vP vQ : Bool → F}
    (o : ∀ i, vO i ≠ 0) (u : ∀ i, vP i ≠ 0) (q : ∀ i, vQ i ≠ 0)
    {sO : LinearMap.ker (jump vO)} {sP : LinearMap.ker (jump vP)}
    {sQ : LinearMap.ker (jump vQ)}
    (no : sO ≠ 0) (nu : sP ≠ 0) (nq : sQ ≠ 0)
    {z y : F}
    (O : linearValue sO.val.1 p.origin 1 = 0)
    (P : linearValue sP.val.1 z 1 = 0) (Q : linearValue sQ.val.1 y 1 = 0)
    (p₀ : p.Section z m.xP m.yP) (q₀ : p.Marked y m.other)
    (poles : EPI.Elliptic.MarkedCubic.Matches b (EPI.Incidence.Coble.canonical-fast)
      (endpoint sO.val.1) (endpoint sP.val.1))
    (other : EPI.Elliptic.MarkedCubic.Matches b (D+(EPI.Mixed.numbers D).x • fast)
      (endpoint sQ.val.1) (endpoint sO.val.1)) :
    A.ByLabel D EPI.Incidence.Coble.FirstNormalNativeConductor.actualOriginalFiniteMarkLabel := by
  have o' := (bridge_zero_iff o no _).mp O
  have z' := (bridge_zero_iff u nu _).mp P
  have y' := (bridge_zero_iff q nq _).mp Q
  rw [z'] at p₀
  rw [y'] at q₀
  exact A.single_of_ends d l p m b o u q o'.symm p₀ q₀
    (CompatibleEnds.of_sections no nu poles) (CompatibleEnds.of_sections nq no other)

end
end EPI.Incidence.Coble.TwoWeights.Applications
