import EPIPlaneFiniteParameter

/-! An order bound from the ranks of two power series spaces and a single transverse coordinate. -/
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

def cutSeries (W : Submodule S (PowerSeries S)) (r : ℕ) : W →ₗ[S] (Fin r → S) :=
  LinearMap.pi fun i => (PowerSeries.coeff i).comp W.subtype

theorem cut_surjective {W : Submodule S (PowerSeries S)}
    {z : PowerSeries S} (b0 : SimpleZero z) {u : PowerSeries S}
    (c0 : PowerSeries.constantCoeff u ≠ 0) (a : ∀ j < r, u*z^j ∈ W) :
    Function.Surjective (cutSeries W r) := by
  intro v
  obtain ⟨x,h,e⟩ := b0.interpolate c0 a (fun j => if p : j < r then v ⟨j,p⟩ else 0)
  refine ⟨⟨x,h⟩,?_⟩
  funext i
  change PowerSeries.coeff i.val x = v i
  simpa only [dite_eq_left i.isLt] using e i.val i.isLt

theorem vanishing_budget (U W : Submodule S (PowerSeries S))
    [FiniteDimensional S U] [FiniteDimensional S W]
    {z : PowerSeries S} (b0 : SimpleZero z) {u : PowerSeries S}
    (c0 : PowerSeries.constantCoeff u ≠ 0) (a : ∀ j < r, u*z^j ∈ W) {g : PowerSeries S} (b : g ≠ 0)
    (c : ∀ x ∈ U, g*x ∈ W) (v : PowerSeries.X ^ r ∣ g) :
    r + finrank S U ≤ finrank S W := by
  let F := cutSeries W r
  let L : U →ₗ[S] W := ((mulLeft S g).domRestrict _).codRestrict _ fun x => c _ x.property
  have j : Function.Injective L :=
    fun _ _ t => Subtype.ext (mul_left_cancel₀ b (congrArg Subtype.val t))
  have h : LinearMap.range L ≤ LinearMap.ker F := by
    rintro _ ⟨x,rfl⟩
    rw [LinearMap.mem_ker]
    funext i
    exact PowerSeries.X_pow_dvd_iff.mp (dvd_mul_of_dvd_left v x.val) i i.isLt
  have t := F.finrank_range_add_finrank_ker
  have eq : LinearMap.range F = ⊤ := range_eq_top.mpr (cut_surjective b0 c0 a)
  rw [eq,finrank_top,finrank_pi,Fintype.card_fin] at t
  have u := Submodule.finrank_mono h
  rw [finrank_range_of_inj j] at u
  omega

end
end EPI.Incidence.Coble.SmoothingWithArcs
