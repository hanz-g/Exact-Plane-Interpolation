import EPIPlaneMarkedCutoff
import EPIPaperIFiniteTateRank

/-! The slow jet length is n−x+1. The analogous fast length is e+9n+1. Negative lengths are read as zero. -/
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
variable {n o i j : ℕ} {S : Type u} [Field S]

variable [Algebra K S]

open LinearMap
open MvPolynomial (totalDegree_mul totalDegree_mul_of_isDomain restrictTotalDegree mem_restrictTotalDegree)
open scoped TensorProduct
variable {d m r : ℕ}

variable {ρ : Coord s →ₐ[K] PowerSeries S}

variable {B C H : Div} {u : Fin 2 → K}

variable {V : Submodule K (Fin (n+1) → Coord s)}

variable [Infinite K] {w : TestRow H → K}

def slowLength (D : Div) (n : ℕ) := ((n:ℤ)-(EPI.Mixed.numbers D).x+1).toNat
def fastLength (D : Div) (n : ℕ) := ((EPI.Mixed.numbers D).e+9*(n:ℤ)+1).toNat

theorem member_lengths (D : Div) (n : ℕ) :
    (EPI.Incidence.Coble.norm slow ≤ 0 ∧ pair D slow - (n:ℤ)*EPI.Incidence.Coble.norm slow <
      (slowLength D n:ℤ)) ∧
    (EPI.Incidence.Coble.norm fast ≤ 0 ∧ pair D fast - (n:ℤ)*EPI.Incidence.Coble.norm fast <
      (fastLength D n:ℤ)) := by
  have g := FastCurve.numbers
  simp only [Prod.mk.injEq] at g
  simp only [slowLength,fastLength,EPI.Mixed.numbers,g.2.2.2.1,g.2.1.2.1]
  omega

theorem slow_covers (a : SlowData D P z) (e : n+o=P.b.toNat) (p : o ≤ 1) :
    P.a.toNat ≤ slowLength D n := by
  have c := a.contact.right
  have d := a.top.1
  have f := a.loss.1
  rw [(a.contact.pairs D).2.1] at d
  unfold slowLength
  unfold Data.ts at d
  omega

theorem fast_power (a : FastData D P z) : 8 ≤ P.a := by
  have t : (0:ℝ) < P.a := by exact_mod_cast (by have := a.contact.left;omega : 0 < P.a)
  have l : 2.37 ≤ (P.b:ℝ)/P.a := a.window.1
  have r : (P.b:ℝ)/P.a < 2.5 := by
    change P.ratio < 2.5
    linarith only [a.window.2.1,a.window.2.2.2.1]
  have w := (le_div_iff₀ t).mp l
  have u := (div_lt_iff₀ t).mp r
  have h₁ : 237*P.a ≤ 100*P.b := by exact_mod_cast
    (by linarith only [w] : 237*(P.a:ℝ) ≤ 100*P.b)
  have h₂ : 2*P.b < 5*P.a := by exact_mod_cast
    (by linarith only [u] : 2*(P.b:ℝ) < 5*P.a)
  have := a.even
  omega

theorem fast_covers (a : FastData D P z) (e : n+o=P.a.toNat) (p : o ≤ 1) :
    P.b.toNat ≤ fastLength D n := by
  have c := fast_power a
  have d := a.top
  rw [(a.contact.pairs D).1] at d
  unfold fastLength
  unfold Data.tf at d
  omega

end
end EPI.Incidence.Coble.SmoothingWithArcs
