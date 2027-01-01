import EPIPlaneBoundedHilbert

/-! Degree filtration of the branch after scalar extension. -/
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

def branchImage (ρ : Coord s →ₐ[K] PowerSeries S) (U : Submodule K (Coord s)) : Submodule S (PowerSeries S) :=
  LinearMap.range ((ρ.toLinearMap.comp U.subtype).liftBaseChange S)

instance finite_branchImage (ρ : Coord s →ₐ[K] PowerSeries S) (U : Submodule K (Coord s)) [FiniteDimensional K U] :
    FiniteDimensional S (branchImage ρ U) := by
  unfold branchImage
  infer_instance

theorem image_rank (a : Function.Injective (ρ.toLinearMap.liftBaseChange S)) (U : Submodule K (Coord s)) :
    finrank S (branchImage ρ U) = finrank K U := by
  let M := U.subtype
  obtain ⟨g,e⟩ := M.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr U.subtype_injective)
  have w : Function.LeftInverse (g.baseChange S) (M.baseChange S) := by
    intro x
    rw [← LinearMap.comp_apply,← LinearMap.baseChange_comp,e,LinearMap.baseChange_id]
    rfl
  rw [branchImage,liftBaseChange_comp,finrank_range_of_inj (f:=(ρ.toLinearMap.liftBaseChange S).comp (M.baseChange S)) (fun _ _ h => w.injective (a h)),finrank_baseChange]

abbrev seriesPiece (ρ : Coord s →ₐ[K] PowerSeries S) (d : ℕ) :=
  branchImage ρ (degreeSpace s d 0)

theorem series_rank (a : Function.Injective (ρ.toLinearMap.liftBaseChange S)) (d : ℕ) :
    finrank S (seriesPiece ρ d) = finrank K (degreeSpace s d 0) :=
  image_rank a _

theorem series_span (ρ : Coord s →ₐ[K] PowerSeries S) (d : ℕ) :
    seriesPiece ρ d = Submodule.span S {x | ∃ p : Bin K, p.totalDegree ≤ d ∧ ρ (res s p) = x} := by
  rw [seriesPiece,branchImage,range_liftBaseChange]
  congr 1
  ext x
  change (∃ p : degreeSpace s d 0, ρ p.val = x) ↔ _
  rw [degreeSpace,ite_eq_left (Nat.zero_le _),Nat.sub_zero]
  constructor
  · rintro ⟨⟨y,p,t,rfl⟩,rfl⟩
    exact ⟨p,(mem_restrictTotalDegree ..).mp t,rfl⟩
  rintro ⟨p,h,rfl⟩
  exact ⟨⟨res s p,p,(mem_restrictTotalDegree ..).mpr h,rfl⟩,rfl⟩

theorem series_mul {x y : PowerSeries S} (a : x ∈ seriesPiece ρ d)
    (b : y ∈ seriesPiece ρ m) : x*y ∈ seriesPiece ρ (d+m) := by
  have t : seriesPiece ρ d * seriesPiece ρ m ≤ seriesPiece ρ (d+m) := by
    rw [series_span,series_span,series_span,Submodule.span_mul_span,Submodule.span_le]
    rintro _ ⟨_,⟨p,h,rfl⟩,_,⟨u,k,rfl⟩,rfl⟩
    exact Submodule.subset_span ⟨p*u,(totalDegree_mul p u).trans (Nat.add_le_add h k),
      by rw [map_mul,map_mul]⟩
  exact t (Submodule.mul_mem_mul a b)

end
end EPI.Incidence.Coble.SmoothingWithArcs
