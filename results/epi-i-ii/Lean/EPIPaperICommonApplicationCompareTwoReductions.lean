import EPIPaperICommonApplicationOrderTwoPeriod

/-! On the original six-coefficient chart the slow scalar comparison only needs an order-two parameter and two rational residue computations in one chart. -/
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
local notation "LF" => LaurentSeries F
open TauCeti
variable [Algebra K S]

theorem MarkedRows.compare_reductions {c : A.ThreeLines D} (d : c.Simple)
    {q : (LaurentSeries F)ˣ} (hq : ‖(q:LF)‖ < 1)
    (h : ‖(q:LF)‖ = ‖(EPI.Elliptic.parameter F).val‖^2)
    {δ : Fin 6 → S} (m : c.PrimitiveModel S (EPI.Mixed.numbers D).x.toNat δ)
    (g : EPI.Elliptic.MarkedCubic.Axes S) (hl : (g.lead:S) = δ 5)
    (he : g.change • ((tateCurveAt q hq).map (algebraMap LF S)) = curve δ)
    (σ : Fin 9 → Fin 9) (b : Fld →+* F)
    (hP : ReducedPoint hq g (b (EPI.Elliptic.w ^ (-2:ℤ)) ^ 2) m.xP m.yP)
    (hT : ReducedMark hq g (b (EPI.Elliptic.scalar D 0 σ))⁻¹ m.other) :
    A.ByLabel D σ := by
  obtain ⟨u,_,lab,a,r⟩ := two_labels hq g D σ b hP hT
  rw [← lab]
  apply A.order_two_period (S:=S) (u:=u) d h
  exact ⟨inferInstance,hq,⟨m.toEquation hq g hl he a r⟩⟩

end
end EPI.Incidence.Coble.TwoWeights.Applications
