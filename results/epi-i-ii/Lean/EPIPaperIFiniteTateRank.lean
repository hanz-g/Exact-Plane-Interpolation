import EPIPlaneTruncatedRank
import EPIEllipticCheckedTruncation
import EPIEllipticDescentBound

/-! A finite certificate on the plane side. Only unfiltered germs up to the stated length are needed. -/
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

def jetLength (e d a : ℕ) := max (e*d+1) a

def FiniteLift (V : Submodule K (Fin (n+1) → Coord s)) (ρ : Coord s →ₐ[K] PowerSeries S)
    (τ : Torus k D) (r : ℕ) : Prop :=
  ∃ a g : PowerSeries (PowerSeries S), LocalChange a g ∧
    ∀ x : V, τ.MatchesTo S n r (pullFrame n a g (fun j => ρ (x.val j)))

theorem GermLift.finite (m : GermLift V ρ τ) (r : ℕ) : FiniteLift V ρ τ r := by
  obtain ⟨a,g,e,w⟩ := m
  exact ⟨a,g,e,fun x => ⟨_,w x,fun _ _ _ => rfl⟩⟩

theorem FiniteLift.project [FiniteDimensional K V] {r : ℕ} (h : P.a.toNat ≤ r)
    (i : ∀ a g, LocalChange a g → Function.Injective
      (((cutRows n r).comp (pullFrame n a g)).comp (branchRead V ρ)))
    (u : SimpleZero (ρ (res s f))) (t : Contact P z) (a : n+o=P.b.toNat)
    (b : EPI.Elliptic.Balanced n (n-2*(EPI.Mixed.numbers D).x) l) (p : 0 < n)
    (w : ∀ x : V, x.val ∈ filtered (profileIdeals (res s f)
        z.num.toNat z.den P.b.toNat P.a.toNat) n)
    (m : FiniteLift V ρ τ r) :
    finrank K V ≤ finrank (LaurentSeries k) (τ.space P z n o) := by
  obtain ⟨v,g,d,c⟩ := m
  have inst : FiniteDimensional S (τ.checked S b p P z o) := τ.finite_checked S b p P z o
  have z0 : 0 ≤ (z:ℝ) := by linarith only [t.lower]
  have j : PowerSeries.X ∣ ρ (res s f) := u.dvd
  have y (x : V) := τ.lift_truncated S b p d P z0 t.upper.le o
    (fun i => ρ (x.val i)) h (c x) (slow_flat t a ρ.toRingHom j (w x))
  refine le_trans ?_ (le_of_eq (τ.checked_rank S b p P z o))
  apply projectedBound (V:=V) (ρ:=ρ) (U:=τ.checked S b p P z o)
    _ (i v g d) ((cutRows n r).comp (τ.observe S b p P z o))
  intro x
  obtain ⟨t,e⟩ := y x
  exact ⟨t,agree_iff.mp e⟩

theorem FiniteLift.bound [FiniteDimensional K V] (h : s ≠ 0)
    (i : Function.Injective (ρ.toLinearMap.liftBaseChange S))
    (u : SimpleZero (ρ (res s f))) (t : Contact P z) (a : n+o=P.b.toNat)
    (b : EPI.Elliptic.Balanced n (n-2*(EPI.Mixed.numbers D).x) l) (p : 0 < n)
    (e : V ≤ boundedFamily s D.1.toNat s.totalDegree n)
    (w : ∀ x : V, x.val ∈ filtered (profileIdeals (res s f)
        z.num.toNat z.den P.b.toNat P.a.toNat) n)
    (m : FiniteLift V ρ τ (jetLength s.totalDegree D.1.toNat P.a.toNat)) :
    finrank K V ≤ finrank (LaurentSeries k) (τ.space P z n o) :=
  m.project (le_max_right _ _) (fun _ _ w =>
    truncated_faithful h i u e w (Nat.lt_of_succ_le (le_max_left _ _))) u t a b p w

end
end EPI.Incidence.Coble.SmoothingWithArcs
