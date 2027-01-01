import EPIPaperIActualBranches
import EPIEllipticFilteredLift

/-! Comparison may take place in an algebraic closure. The ground field of the curve need not embed in a discretely valued field. -/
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

def GermLift (V : Submodule K (Fin (n+1) → Coord s))
    (ρ : Coord s →ₐ[K] PowerSeries S) (τ : Torus k D) : Prop :=
  ∃ a g : PowerSeries (PowerSeries S), LocalChange a g ∧
    ∀ x : V, pullFrame n a g (fun i => ρ (x.val i)) ∈ τ.germSpan S n

theorem GermLift.bound [FiniteDimensional K V] (m : GermLift V ρ τ)
    (i : Function.Injective (ρ.toLinearMap.liftBaseChange S))
    (u : PowerSeries.X ∣ ρ (res s f)) (t : Contact P z) (a : n+o=P.b.toNat)
    (b : EPI.Elliptic.Balanced n (n-2*(EPI.Mixed.numbers D).x) l) (p : 0 < n)
    (e : ∀ x : V, x.val ∈ filtered (profileIdeals (res s f)
        z.num.toNat z.den P.b.toNat P.a.toNat) n) :
    finrank K V ≤ finrank (LaurentSeries k) (τ.space P z n o) := by
  obtain ⟨v,g,w,h⟩ := m
  have inst : FiniteDimensional S (τ.checked S b p P z o) := τ.finite_checked S b p P z o
  have z0 : 0 ≤ (z:ℝ) := by linarith only [t.lower]
  have y (x : V) := τ.lift_checked S b p w P z0 t.upper.le o
    (fun i => ρ (x.val i)) (h x) (slow_flat t a ρ.toRingHom u (e x))
  refine le_trans ?_ (le_of_eq (τ.checked_rank S b p P z o))
  exact branchBound (S:=S) (V:=V) (U:=τ.checked S b p P z o) i w (τ.observe S b p P z o) y

end
end EPI.Incidence.Coble.SmoothingWithArcs
