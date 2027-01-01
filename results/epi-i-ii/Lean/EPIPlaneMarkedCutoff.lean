import EPIPlaneLeadingSeries
import EPIPlaneTruncatedRank

/-! An explicit test length controlled by intersection on the blowup. It applies to both members in their original frames. -/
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

theorem marked_rows (g : Actual v H s) (inj : Function.Injective v)
    (i : Function.Injective (ρ.toLinearMap.liftBaseChange S))
    (q : AtPoint ρ u) (a : ∀ j, u ≠ markCoordinate (v j))
    (t : SimpleZero (ρ (res s f))) (d : 0 ≤ D.1)
    (e : V ≤ boundedFamily s D.1.toNat s.totalDegree n) (p : V ≤ charts g D w n)
    (L : ℕ → ℤ) (l : ∀ j ≤ n, pair (D-(j:ℤ) • H) H < L j)
    {x : S ⊗[K] V} (c : ∀ j : Fin (n+1), ∀ k : ℕ, (k:ℤ) < L j.val →
      coeff k (branchRead V ρ x j) = 0) : x = 0 := by
  by_contra h
  obtain ⟨j,y,jm,jz⟩ := highest_series g d e p i h
  have v := marked_bezout g inj i q a t y jm jz (r:=(L j.val).toNat)
    (PowerSeries.X_pow_dvd_iff.mpr (fun k hk => c j k (Int.lt_toNat.mp hk)))
  have h' := l j.val (Nat.le_of_lt_succ j.isLt)
  omega

theorem marked_cutoff (g : Actual v H s) (inj : Function.Injective v)
    (i : Function.Injective (ρ.toLinearMap.liftBaseChange S))
    (q : AtPoint ρ u) (a : ∀ j, u ≠ markCoordinate (v j))
    (t : SimpleZero (ρ (res s f))) (d : 0 ≤ D.1)
    (e : V ≤ boundedFamily s D.1.toNat s.totalDegree n) (p : V ≤ charts g D w n)
    (b : EPI.Incidence.Coble.norm H ≤ 0)
    (l : pair D H - (n:ℤ)*EPI.Incidence.Coble.norm H < (r:ℤ))
    {x : S ⊗[K] V} (c : ∀ j, ∀ k < r, coeff k (branchRead V ρ x j) = 0) : x = 0 := by
  refine marked_rows g inj i q a t d e p (fun _ => (r:ℤ)) ?_
    (fun j k hk => c j k (Int.ofNat_lt.mp hk))
  intro j hj
  rw [sub_eq_add_neg,pair_add,pair_neg,pair_scale]
  have z := mul_le_mul_of_nonpos_right (Int.ofNat_le.mpr hj) b
  unfold EPI.Incidence.Coble.norm at l z
  omega

theorem marked_faithful (g : Actual v H s) (inj : Function.Injective v)
    (i : Function.Injective (ρ.toLinearMap.liftBaseChange S))
    (q : AtPoint ρ u) (a : ∀ j, u ≠ markCoordinate (v j))
    (t : SimpleZero (ρ (res s f))) (d : 0 ≤ D.1)
    (e : V ≤ boundedFamily s D.1.toNat s.totalDegree n) (p : V ≤ charts g D w n)
    (b : EPI.Incidence.Coble.norm H ≤ 0)
    (l : pair D H - (n:ℤ)*EPI.Incidence.Coble.norm H < (r:ℤ))
    {A G : PowerSeries (PowerSeries S)} (w : LocalChange A G) :
    Function.Injective (((cutRows n r).comp (pullFrame n A G)).comp (branchRead V ρ)) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x k
  apply marked_cutoff g inj i q a t d e p b l
  exact w.rectangular (x:=branchRead V ρ x) (r:=r) k

end
end EPI.Incidence.Coble.SmoothingWithArcs
