import EPIPaperILinkedComparisonModel
import EPIPaperICentralSequenceCriterion

/-! A successful test of the small plane matrix supplies a witness for the asymptotic criterion, with arbitrary relabelling. -/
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
variable {v : Ten → K × K} {f s : Bin K}
  {D T : Div} {a c q p : ℕ} {es ef ts : ℤ}
variable {X : Actual v fast f} {Y : Actual v slow s}
variable {m : TenOrders} {d : ℕ} {σ : Equiv.Perm Ten}
open Filter Topology

theorem labelled_euler (m : TenOrders) (d : ℕ) (σ : Equiv.Perm Ten) :
    (euler (planeData (m ∘ σ) d)).toNat ≤ tri (d+1) - jetLength m := by
  let D := planeData (m ∘ σ) d
  have j : jetLength (ordersOf D) = jetLength m := by
    have e : ordersOf D = m ∘ σ := by funext i; simp [ordersOf,D,planeData]
    rw [e]
    exact Equiv.sum_comp σ (fun i => tri (m i))
  have t := jet_euler (D:=D) (Int.natCast_nonneg d)
  have b : D.1.toNat = d := Int.toNat_natCast _
  rw [b,j] at t
  change (euler D).toNat ≤ _
  omega

theorem plane_attains [Infinite K] (X : Actual v fast f) (Y : Actual v slow s)
    (e : planeData (m ∘ σ) d = D)
    (hq : 0 < q) (hp : 0 < p) (ha : 0 < a) (hc : 0 < c)
    (u : TestRow fast → K) (l : TestRow slow → K)
    (h : (planeCount D v f s u l q p a c : ℤ) ≤ max 0 (euler D)) : attains X Y m d := by
  subst D
  refine ⟨σ,u,l,q,p,a,c,hq,hp,ha,hc,?_⟩
  dsimp only [centralCount]
  rw [plane_eq _ X Y] at h
  exact le_trans (by omega) (labelled_euler m d σ)

end
end EPI.Incidence.Coble.SmoothingWithArcs
