import EPIEllipticBranchLift

/-! The crossing and the correction vector are fixed. The two tests may use different ramified parameters. -/
namespace EPI.Incidence.Coble.SmoothingWithArcs
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies
universe u
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Normal EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.Bridge
open EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.FastCurve EPI.Incidence.Coble.BlowBase
open EPI.Incidence.Coble.SmoothFiber EPI.Incidence.Coble.NormalBase
open EPI.Incidence.Coble.ParameterOpen EPI.Incidence.Coble.CommonOpen
open EPI.Incidence.Image EPIOneMarkedRees
open EPI.Incidence.Coble.Crossing EPI.Incidence.Coble.CenterMeet
open EPI.Incidence.Coble.CurveField EPI.Incidence.Coble.MarkedSlice
open EPI.Incidence.Coble.IntegralSpecialization EPI.Incidence.Coble.Cusp
open EPIShared.ActualAtSitesMatrix BiranII Module
attribute [local instance 2100] Field.toCommRing
variable {K : Type u} [Field K]

open TwoWeights ShortContact

open CentralJets EPI.Directional

open EPI.ActualNormalConnecting Transverse

open AlgebraicGeometry.Scheme.Modules
open EPI.PolynomialJet
open BiranII.NativeStandardProjectivePlaneIntegral

open TangentBase (ConormalPair conormal_pair)

open Germ
open EPI.Mixed Filter Topology


open EPI.Elliptic
open scoped TensorProduct
variable {v : Ten → K × K} {f s : Bin K}
variable {Y : Actual v slow s} {D : Div} {P : Powers} {z : ℚ}

open EPIPaperI.ActualInitialWeightIdeals PowerSeries
variable {n o i j : ℕ} {S : Type*} [Field S]

open scoped LaurentSeries
variable {k : Type*} [Field k] [CharZero k] {l : ℕ → ℤ}

abbrev SlowSection (Y : Actual v slow s) (D : Div) (P : Powers) (z : ℚ) (f : Bin K)
    (t : TestRow slow → K) (n : ℕ) :=
  space Y D f t z.num.toNat z.den P.b.toNat P.a.toNat n

def BranchAt (k : Type*) [Field k] [CharZero k] (Y : Actual v slow s)
    (D : Div) (P : Powers) (z : ℚ) (f : Bin K) (t : TestRow slow → K) (n : ℕ) : Prop :=
  ∃ φ : K →+* LaurentSeries k, letI := φ.toAlgebra
    ∃ (ρ : Coord s →ₐ[K] PowerSeries (LaurentSeries k)) (τ : Torus k D),
      Function.Injective (ρ.toLinearMap.liftBaseChange (LaurentSeries k)) ∧
      PowerSeries.X ∣ ρ (res s f) ∧ Matches (SlowSection Y D P z f t n) ρ τ

variable {t : TestRow slow → K}

theorem BranchAt.bound (h : BranchAt k Y D P z f t n)
    (b : EPI.Elliptic.Balanced n (n-2*(EPI.Mixed.numbers D).x) l)
    (q : Contact P z) (a : n+o=P.b.toNat) (p : 0 < n) :
    ∃ τ : Torus k D, finrank K (SlowSection Y D P z f t n) ≤
      finrank (LaurentSeries k) (τ.space P z n o) := by
  obtain ⟨φ,h⟩ := h
  let := φ.toAlgebra
  obtain ⟨ρ,τ,e,y,r⟩ := h
  exact ⟨τ,r.bound e y q a b p (fun x => x.property.1.2)⟩

end
end EPI.Incidence.Coble.SmoothingWithArcs
