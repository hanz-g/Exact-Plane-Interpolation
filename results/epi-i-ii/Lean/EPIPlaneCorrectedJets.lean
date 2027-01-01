import EPIPlaneBranchBezout
import EPIPlaneSymbolTests

/-! Uniform simultaneous reduction of representatives for the marked Hilbert filtration. -/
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

theorem synchronize (h : Function.Injective v) (n : Ten → ℕ) :
    ∃ d : ℕ, ∀ a : Ten → Bin K, ∃ p : Bin K, p.totalDegree ≤ d ∧
      ∀ i, p - a i ∈ markedIdeal (v i) ^ n i := by
  obtain ⟨d,e⟩ := jet_bound h n
  refine ⟨d,fun a => ?_⟩
  let w : LocalValues n v := fun i => Ideal.Quotient.mk _ (a i)
  obtain ⟨c,t⟩ := LinearMap.range_eq_top.mp (e d le_rfl) (localJet n v w)
  rw [← intersectionJet_polynomial n v h] at t
  have eq : allClasses n v (polynomial K (d+1) c) = w := (localJet n v).injective t
  exact ⟨_,polynomial_degree c,fun i => Ideal.Quotient.eq.mp (congrFun eq i)⟩

theorem common_representative (h : Function.Injective v) (s : Bin K) (n : Ten → ℕ) :
    ∃ N : ℕ, ∀ B : Div, ordersOf B = n → N ≤ B.1.toNat → ∀ g : Bin K,
      g.totalDegree ≤ B.1.toNat → (∀ i, res s g ∈ jetIdeal s (v i) (n i)) →
      res s g ∈ W v s B := by
  obtain ⟨d,e⟩ := synchronize h n
  refine ⟨s.totalDegree+d,?_⟩
  intro B a t g u b
  choose w l using fun i => (jetIdeal_iff (v i) (n i) g).mp (b i)
  obtain ⟨p,k,r⟩ := e w
  refine mem_W.mpr ⟨g-s*p,mem_sections.mpr ⟨(MvPolynomial.totalDegree_sub ..).trans
    (max_le u ((totalDegree_mul ..).trans (by omega))),?_⟩,?_⟩
  · intro i
    rw [a,show g-s*p = (g-s*w i)-s*(p-w i) by ring]
    exact Ideal.sub_mem _ (l i) (Ideal.mul_mem_left _ _ (r i))
  rw [map_sub,map_mul,show res s s = 0 from res_zero.mpr dvd_rfl,zero_mul,sub_zero]

end
end EPI.Incidence.Coble.SmoothingWithArcs
