import EPIEllipticTateExpansion
import EPIEllipticGeometricTransfer

/-! Matching the original quotient exponent with transverse degree at the crossing. -/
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

theorem slow_order (t : Contact P z) (a : n+o=P.b.toNat) (d : j ≤ n) :
    (EPI.Elliptic.rows P.a z o j).toNat = TwoWeights.order z.num.toNat z.den P.b.toNat P.a.toNat (n-j) := by
  have s : (↑(o+j:ℕ):ℝ)*(z:ℝ) = (↑(z.num.toNat*(o+j):ℕ):ℝ)/z.den := by
    rw [← t.numerator.2,Nat.cast_mul,← mul_div_assoc,mul_comm]
  have r : P.a = P.a.toNat := by have := t.left; omega
  rw [EPI.Elliptic.rows,TwoWeights.order,show P.b.toNat-(n-j) = o+j by omega,
    ← Nat.cast_add,s,Int.floor_div_natCast,Int.floor_natCast,← Int.natCast_ediv]
  nth_rw 1 [r]
  rw [Int.toNat_sub]

def reversed (ρ : Coord s →+* PowerSeries S) (x : Fin (n+1) → Coord s) (j : ℕ) :=
  ρ (x ⟨n-j,by omega⟩)

theorem slow_flat (t : Contact P z) (a : n+o=P.b.toNat)
    (ρ : Coord s →+* PowerSeries S) (b : PowerSeries.X ∣ ρ (res s f))
    {x : Fin (n+1) → Coord s}
    (h : x ∈ filtered (profileIdeals (res s f) z.num.toNat z.den P.b.toNat P.a.toNat) n) :
    FlatJet n (EPI.Elliptic.rows P.a z o) (reversed ρ x) := by
  rw [flat_dvd]
  intro j d
  have u := Ideal.mem_span_singleton.mp (h ⟨n-j,by omega⟩)
  have w := map_dvd ρ u
  rw [map_pow] at w
  rw [slow_order t a d]
  exact dvd_trans (pow_dvd_pow_of_dvd b _) w

end
end EPI.Incidence.Coble.SmoothingWithArcs
