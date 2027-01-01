import EPIPlaneTensorColumns

/-! The highest surviving symbol remains unchanged under every translation and has the exact residual mark orders. -/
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

variable {j : Fin (n+1)} {y : Fin (n+1) → Coord s} {w : TestRow H → K}

theorem leading_translate (l : Ten) (a : ∀ i, j < i → y i = 0) :
    translateAt v s w l n y j = y j := by
  change TwoWeights.shift 1 (res s (representative v w l)) y j = _
  rw [TwoWeights.shift,Finset.sum_eq_single j]
  · simp [TwoWeights.entry]
  · intro k _ t
    rcases lt_or_gt_of_ne t with h|h
    · simp [TwoWeights.entry,Nat.choose_eq_zero_of_lt (show k.val < j.val from h)]
    rw [a k h,zero_mul]
  simp

theorem leading_depth (g : Actual v H s) (D : Div) (l : Ten) (j : ℕ) :
    depth H D l j = ordersOf (D-(j:ℤ) • H) l := by
  simp only [depth,ordersOf,Prod.snd_sub,Prod.smul_snd,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  have t : ((H.2 l).toNat*j:ℕ) = (j:ℤ) * H.2 l := by
    rw [Nat.cast_mul,Int.toNat_of_nonneg (g.positive l),mul_comm]
  omega

theorem leading_class [Infinite K] (g : Actual v H s) (d : 0 ≤ D.1)
    (e : y ∈ boundedFamily s D.1.toNat s.totalDegree n)
    (p : y ∈ charts g D w n) (a : ∀ i, j < i → y i = 0) (nz : y j ≠ 0) :
    0 ≤ (D-(j.val:ℤ) • H).1 ∧ MarkedOrder v s (D-(j.val:ℤ) • H) (y j) := by
  have u : y j ∈ degreeSpace s D.1.toNat (j.val*s.totalDegree) := e j (Set.mem_univ _)
  rw [degreeSpace] at u
  split at u
  case isFalse => exact False.elim (nz (by simpa using u))
  rename_i l
  have eq : (D-(j.val:ℤ) • H).1 = D.1 - ((j.val*s.totalDegree:ℕ):ℤ) := by
    rw [Prod.fst_sub,Prod.smul_fst,smul_eq_mul,Nat.cast_mul,g.degree]
  obtain ⟨r,k,t⟩ := u
  refine ⟨by omega,⟨r,?_,t⟩,?_⟩
  · have := (mem_restrictTotalDegree ..).mp k
    omega
  intro i
  rw [charts_plane,planeTests,Submodule.mem_iInf] at p
  have h : translateAt v s w i n y j ∈ jetIdeal s (v i) (depth H D i j) := p i j
  rwa [leading_translate i a,leading_depth g] at h

end
end EPI.Incidence.Coble.SmoothingWithArcs
