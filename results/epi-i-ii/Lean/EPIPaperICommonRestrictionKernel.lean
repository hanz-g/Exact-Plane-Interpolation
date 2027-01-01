import EPI.CobleDimensionAll
import EPIPaperICommonLineTargetBound

/-! Both geometric restriction kernels, with zero sections below degree zero. -/
namespace EPI.Incidence.Coble.TwoWeights.Disk
open AlgebraicGeometry CategoryTheory
open EPI.Incidence.Marked hiding X
open AlgebraicGeometry.Scheme.Modules
open ProjectiveMarks BlowCenter BlowBase Hartogs
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open BiranII Module IntegralSpecialization
open Bridge Seam Smoothing MarkedSlice PowerSeries
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
attribute [local instance] Hartogs.over
variable {K : Type u} [Field K] {b : Ten → PowerSeries K × PowerSeries K}
variable (e : Function.Injective (centres b)) {D T A B : Div} {x y : coeffRing K} {q p a c w : ℕ}

open CentralJets Cusp Germ MarkedCharts

attribute [local instance 2100] Field.toCommRing
variable {v : Ten → K × K} {W : Variables → PowerSeries K} {f s : Bin K}
  {r : TestRow fast → K} {l : TestRow slow → K}

open EPI.Incidence.Coble.SmoothingWithArcs
open EPI.Incidence.Coble.Transverse EPI.Incidence.Coble.Normal
variable {H : Germ.Chart} {k : Ten × Fin 2} {J : Columns K}
variable {U : Coker v fast} {V : Coker v slow}

open EPI.ActualNormalConnecting
open BinaryFrame (OnDivisor Wspace LineFrame target obey along)
attribute [local instance] overClosed
open EPI.PolynomialJet
variable {i : Function.Injective v} {C : Realized K (strict v A)} {B₀ : Realized K (strict v B)}
  {σ : TestRow A → K} {Y : Actual v A f}



variable [IsIntegral C.ideal.subscheme] (F : PlaneAtlas i C B₀ Y D T s σ)

include F
theorem PlaneAtlas.vanish_iff (n : ¬ f ∣ s) (x : Γ(strict v T,⊤)) :
    along C (strict v T) x = 0 ↔ Coble.restrictTo v f T (planeEquiv i T x) = 0 := by
  have k := F.residual.read_injective (L:=BinaryFrame.onCurve C (markedLine (separate i) T))
    (BinaryFrame.nonempty_of_section (F.nonzero n))
  change _ ↔ res f (planeEquiv i T x).val = 0
  refine k.eq_iff.symm.trans (Iff.trans ?_ F.chart.faithful.eq_iff)
  refine iff_of_eq (congrArg₂ Eq (F.compare x) ?_)
  simp [BinaryFrame.LineFrame.read]
  exact map_zero _

theorem PlaneAtlas.dim_kernel (n : ¬ f ∣ s) (d : 0 ≤ T.1) :
    finrank K (LinearMap.ker (along C (strict v T))) = h0 v (T-A) := by
  have e : Submodule.map (planeEquiv i T).toLinearMap (LinearMap.ker (along C (strict v T))) =
      LinearMap.ker (Coble.restrictTo v f T) := by
    ext y
    obtain ⟨x,rfl⟩ := (planeEquiv i T).surjective y
    rw [Submodule.mem_map_equiv]
    simp only [LinearEquiv.symm_apply_apply, LinearMap.mem_ker,F.vanish_iff n]
  refine ((planeEquiv i T).ofSubmodules _ _ e).finrank_eq.trans ?_
  have h := Y.full_exact (b:=T) d
  rw [h0_eq d] at h
  unfold Coble.W at h
  exact Nat.add_left_cancel ((Coble.restrictTo v f T).finrank_range_add_finrank_ker.trans h.symm)

end
end EPI.Incidence.Coble.TwoWeights.Disk
