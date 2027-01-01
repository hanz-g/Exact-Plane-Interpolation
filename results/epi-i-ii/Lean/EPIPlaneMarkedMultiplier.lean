import EPIPlaneCorrectedJets

/-! Mark conditions on one coefficient and its action in all sufficiently high degrees. -/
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

theorem mark_unit (a : ∀ i, u ≠ markCoordinate (v i)) (n : Ten → ℕ) :
    ∃ p : Bin K, MvPolynomial.eval u p ≠ 0 ∧ ∀ i, p ∈ markedIdeal (v i) ^ n i := by
  choose j h using fun i => Function.ne_iff.mp (a i)
  refine ⟨∏ i, markedGenerator (v i) (j i) ^ n i,?_,fun i =>
    Ideal.prod_mem _ (Finset.mem_univ i) (Ideal.pow_mem_pow (markedGenerator_mem _ _) _)⟩
  rw [map_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  rw [map_pow,markedGenerator,map_sub,MvPolynomial.eval_X,MvPolynomial.eval_C]
  exact pow_ne_zero _ (sub_ne_zero.mpr (h i))

def MarkedOrder (v : Ten → K × K) (s : Bin K) (B : Div) (y : Coord s) : Prop :=
  (∃ g : Bin K, g.totalDegree ≤ B.1.toNat ∧ res s g = y) ∧
    ∀ i, y ∈ jetIdeal s (v i) (ordersOf B i)

theorem MarkedOrder.multiply (h : Function.Injective v) (s : Bin K) (B : Div)
    (l : 0 ≤ B.1) (m : Ten → ℤ) :
    ∃ d : ℤ, 0 ≤ d ∧ ∀ C : Div, C.2 = m → d ≤ C.1 →
      ∀ y, MarkedOrder v s B y → ∀ x ∈ W v s C, x*y ∈ W v s (C+B) := by
  let n (i : Ten) := (m i+B.2 i).toNat
  obtain ⟨N,u⟩ := common_representative h s n
  refine ⟨N,by omega,?_⟩
  rintro C t k _ ⟨⟨g,e,rfl⟩,b⟩ x p
  have a : ordersOf (C+B) = n := by funext j; simp [ordersOf,n,t]
  obtain ⟨w,o,rfl⟩ := mem_W.mp p
  obtain ⟨r,z⟩ := mem_sections.mp o
  rw [← map_mul]
  apply u (C+B) a (by rw [Prod.fst_add];omega) (w*g)
  · exact (totalDegree_mul ..).trans (by rw [Prod.fst_add];omega)
  intro i
  obtain ⟨q,f⟩ := (jetIdeal_iff (v i) _ g).mp (b i)
  refine (jetIdeal_iff ..).mpr ⟨w*q,?_⟩
  rw [show w*g-s*(w*q) = w*(g-s*q) by ring]
  have j : n i ≤ ordersOf C i + ordersOf B i := by unfold n ordersOf; rw [t];omega
  apply Ideal.pow_le_pow_right j
  rw [pow_add]
  exact Ideal.mul_mem_mul (z i) f

end
end EPI.Incidence.Coble.SmoothingWithArcs
