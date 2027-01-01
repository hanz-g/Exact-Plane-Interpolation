import EPIEllipticTaperedLift
import EPIPaperIMarkedLengths

/-! Injectivity and rank on the actual member using the shorter test in each quotient degree. -/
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

open EPI.Incidence.Coble.MarkedMeet
variable {u : Fin 2 → K}

open scoped LaurentSeries
variable {k : Type u} [Field k] [CharZero k] [Algebra (LaurentSeries k) S]
    {ρ : Coord s →ₐ[K] PowerSeries S} {τ : Torus k D} {l : ℕ → ℤ}
    {V : Submodule K (Fin (n+1) → Coord s)}

def SampleLift (V : Submodule K (Fin (n+1) → Coord s)) (ρ : Coord s →ₐ[K] PowerSeries S)
    (τ : Torus k D) (P : Powers) (z : ℚ) (o : ℕ) : Prop :=
  ∃ a g : PowerSeries (PowerSeries S), LocalChange a g ∧
    ∀ x : V, readSteps n (taper D P z n o) (pullFrame n a g (fun i => ρ (x.val i))) ∈
      τ.samples S P z n o

theorem SampleLift.bound [Infinite K] [FiniteDimensional K V]
    {w : TestRow slow → K} {Y : Actual v slow s} (inj : Function.Injective v)
    (i : Function.Injective (ρ.toLinearMap.liftBaseChange S))
    (q : AtPoint ρ u) (e : ∀ j, u ≠ markCoordinate (v j))
    (y : SimpleZero (ρ (res s f))) (d : 0 ≤ D.1)
    (t : Contact P z) (r : n+o=P.b.toNat)
    (b : EPI.Elliptic.Balanced n (n-2*(EPI.Mixed.numbers D).x) l) (p : 0 < n)
    (v0 : V ≤ SlowSection Y D P z f w n) (m : SampleLift V ρ τ P z o) :
    finrank K V ≤ finrank (LaurentSeries k) (τ.space P z n o) := by
  obtain ⟨a,g,h,s0⟩ := m
  have inst := τ.finite_checked S b p P z o
  let R := readSteps (S:=S) n (taper D P z n o)
  have j : Function.Injective ((R.comp (pullFrame n a g)).comp (branchRead V ρ)) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    exact marked_rows (V:=V) (w:=w) Y inj i q e y d (fun _ l => (v0 l).1.1)
      (fun _ l => (v0 l).2) (fun j => taper D P z n o (n-j)) (taper_degree D P z n o)
      (x:=x) (h.steps (x:=branchRead V ρ x) (taper_stair t D n o) hx)
  refine le_trans ?_ (le_of_eq (τ.checked_rank S b p P z o))
  apply projectedBound (V:=V) (ρ:=ρ) (U:=τ.checked S b p P z o)
    _ j (R.comp (τ.observe S b p P z o))
  intro x
  exact τ.lift_samples S b p h P t o (fun i => ρ (x.val i)) (s0 x)
    (slow_flat t r ρ.toRingHom y.dvd (v0 x.property).1.2)

end
end EPI.Incidence.Coble.SmoothingWithArcs
