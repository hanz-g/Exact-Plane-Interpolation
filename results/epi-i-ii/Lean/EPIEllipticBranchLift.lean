import EPIEllipticBranchBound
import EPIEllipticTorusEvaluation

/-! On a geometric branch, matching the unshifted germs of individual sections implies the required dimensional bound. -/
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
variable {k : Type*} [Field k] [CharZero k] [Algebra K (LaurentSeries k)]
    {ρ : Coord s →ₐ[K] PowerSeries (LaurentSeries k)} {τ : Torus k D}
    {l : ℕ → ℤ} {V : Submodule K (Fin (n+1) → Coord s)}

def Matches (V : Submodule K (Fin (n+1) → Coord s))
    (ρ : Coord s →ₐ[K] PowerSeries (LaurentSeries k)) (τ : Torus k D) : Prop :=
  ∃ a g : PowerSeries (PowerSeries (LaurentSeries k)), LocalChange a g ∧
    ∀ x : V, ∃ c, τ.Recurs n c ∧
      ∀ j ≤ n, coeff j (τ.germ n c) =
        coeff j (evaluateFrame a g n (reversed ρ.toRingHom x.val))

theorem Matches.bound [FiniteDimensional K V] (m : Matches V ρ τ)
    (i : Function.Injective (ρ.toLinearMap.liftBaseChange (LaurentSeries k)))
    (u : PowerSeries.X ∣ ρ (res s f)) (t : Contact P z)
    (a : n+o = P.b.toNat) (b : EPI.Elliptic.Balanced n (n-2*(EPI.Mixed.numbers D).x) l) (p : 0 < n)
    (e : ∀ x : V, x.val ∈ filtered (profileIdeals (res s f)
        z.num.toNat z.den P.b.toNat P.a.toNat) n) :
    finrank K V ≤ finrank (LaurentSeries k) (τ.space P z n o) := by
  obtain ⟨v,g,w,h⟩ := m
  have := τ.finite b p P z o
  apply branchBound i w (τ.evaluate b p P z o)
  intro x
  obtain ⟨c,q,r⟩ := h x
  have d := slow_flat t a ρ.toRingHom u (e x)
  have z0 : 0 ≤ (z:ℝ) := by linarith [t.lower]
  have y := (w.original_rows z0 t.upper.le P.a n o _).mpr d
  have j : c ∈ τ.space P z n o := by
    apply (τ.mem b p q P z o).mpr
    intro j l k s
    exact (congrArg (PowerSeries.coeff k) (r j l)).trans (y j l k s)
  refine ⟨⟨c,j⟩,?_⟩
  funext j
  rw [pullFrame_coeff]
  exact r j (Nat.le_of_lt_succ j.isLt)

end
end EPI.Incidence.Coble.SmoothingWithArcs
