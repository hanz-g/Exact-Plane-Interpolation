import EPIEllipticMarkedCubicReadOriginalPoints
import EPIPaperICommonApplicationCompareTwoReductions

/-! The original six coefficients, two distinct contact tangents and the marked projective sections suffice. The input involves no uniformization parameters or norm inequalities. -/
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

theorem MarkedRows.single_of_bridge {c : A.ThreeLines D} (d : c.Simple)
    (δ : Fin 6 → PowerSeries F) (g : EPI.Elliptic.MarkedCubic.Axes (PowerSeries F))
    (l : g.lead.val = δ 5)
    (h : AtNode (g.change⁻¹ • curve δ)) (B : BridgeChart (g.change⁻¹ • curve δ) R)
    (m : c.PrimitiveModel S (EPI.Mixed.numbers D).x.toNat (emb ∘ inc ∘ δ))
    (σ : Fin 9 → Fin 9) (b : Fld →+* F)
    (hP : OldPoint δ g (b (EPI.Elliptic.w ^ (-2:ℤ)) ^ 2) m.xP m.yP)
    (hT : OldMark δ g (b (EPI.Elliptic.scalar D 0 σ))⁻¹ m.other) :
    A.ByLabel D σ := by
  obtain ⟨q,hq,f,u,k,a,e,_,_⟩ := B.period h
  have x := read_original_point hq δ g a l e hP
  have y := read_original_mark hq δ g a l e hT
  apply A.compare_reductions d hq k m (((g.thenChange f).map inc).map emb) _ _ σ b x y
  · exact congrArg (fun z => emb (inc z)) l
  · change (((g.thenChange f).change.map inc).map emb) • _ = _
    rw [map_variableChange,g.then_equation f inc _ δ e,map_curve,map_curve]

end
end EPI.Incidence.Coble.TwoWeights.Applications
