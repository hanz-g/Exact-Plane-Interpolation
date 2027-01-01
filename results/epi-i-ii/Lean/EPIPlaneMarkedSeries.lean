import EPIPlaneMarkedMultiplier
import EPIPlaneCenteredSeries

/-! Use scalar combinations of restrictions with the prescribed mark conditions. -/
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

def markedSpan (v : Ten → K × K) (ρ : Coord s →ₐ[K] PowerSeries S) (B : Div) :=
  Submodule.span S {x | ∃ y, MarkedOrder v s B y ∧ ρ y = x}

theorem in_branchImage {U : Submodule K (Coord s)} {y : Coord s}
    (ρ : Coord s →ₐ[K] PowerSeries S) (h : y ∈ U) : ρ y ∈ branchImage ρ U := by
  rw [branchImage,range_liftBaseChange]
  exact Submodule.subset_span ⟨⟨y,h⟩,rfl⟩

theorem image_mul {x y : PowerSeries S} (a : y ∈ markedSpan v ρ B)
    (b : x ∈ branchImage ρ (W v s C))
    (m : ∀ y, MarkedOrder v s B y → ∀ x ∈ W v s C, x*y ∈ W v s (C+B)) :
    y*x ∈ branchImage ρ (W v s (C+B)) := by
  have t : markedSpan v ρ B * branchImage ρ (W v s C) ≤ branchImage ρ (W v s (C+B)) := by
    conv_lhs => rw [markedSpan,branchImage,range_liftBaseChange,Submodule.span_mul_span]
    rw [Submodule.span_le]
    rintro _ ⟨_,⟨z,h,rfl⟩,_,⟨u,rfl⟩,rfl⟩
    change ρ z * ρ u.val ∈ branchImage ρ _
    rw [mul_comm,← map_mul]
    exact in_branchImage ρ (m z h _ u.property)
  exact t (Submodule.mul_mem_mul a b)

theorem high_at_point (q : AtPoint ρ u) (a : ∀ i, u ≠ markCoordinate (v i))
    (f : Bin K) (m : Ten → ℤ) (r : ℕ) :
    ∃ N : ℕ, ∃ x : PowerSeries S, PowerSeries.constantCoeff x ≠ 0 ∧
    ∀ C : Div, C.2 = m → N ≤ C.1.toNat →
    ∀ j < r, x*ρ (res s f)^j ∈ branchImage ρ (W v s C) := by
  obtain ⟨p,c,h⟩ := mark_unit a (fun i => (m i).toNat)
  refine ⟨p.totalDegree+r*f.totalDegree,ρ (res s p),?_,?_⟩
  · rw [q p]
    exact (map_ne_zero_iff _ (algebraMap K S).injective).mpr c
  intro C k e j l
  rw [← map_pow,← map_mul,← map_pow,← map_mul]
  apply in_branchImage
  refine mem_W.mpr ⟨p*f^j,mem_sections.mpr ⟨?_,?_⟩,rfl⟩
  · have d := (MvPolynomial.totalDegree_pow f j).trans (Nat.mul_le_mul_right _ l.le)
    exact (totalDegree_mul ..).trans (by omega)
  intro i
  rw [ordersOf,k]
  exact Ideal.mul_mem_right _ _ (h i)

end
end EPI.Incidence.Coble.SmoothingWithArcs
