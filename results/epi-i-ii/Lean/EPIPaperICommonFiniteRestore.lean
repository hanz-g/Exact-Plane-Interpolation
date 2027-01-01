import EPIActualDiskCodimension
import EPIPaperICommonReadPredecessor

/-! Multiplication by the two fixed equations identifies a subspace of the residual linear series. -/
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


variable (i : Function.Injective v)


def restore (T : Div) (f s : Bin K) (a c : ℕ) : Γ(strict v T,⊤) →ₗ[K] Bin K :=
  (putBack v T f s a c).comp (planeEquiv i T).toLinearMap

def restored (D T : Div) (f s : Bin K) (a c : ℕ) (P : Submodule K Γ(strict v T,⊤)) :=
  (P.map (restore i T f s a c)).comap (plane e D)

theorem restore_inj (T : Div) (hf : f ≠ 0) (hs : s ≠ 0) (a c : ℕ) :
    Function.Injective (restore i T f s a c) := by
  intro x y h
  apply (planeEquiv i T).injective
  apply Subtype.ext
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero a hf) (pow_ne_zero c hs)) h

theorem restored_rank (D T : Div) (f s : Bin K) (a c w : ℕ)
    (P : Submodule K Γ(strict v T,⊤)) :
    finrank K (imageAt e D w ⊓ restored e i D T f s a c P : Submodule K _) ≤
      finrank K P := by
  have : Module.Finite K Γ(strict v T,⊤) := Module.Finite.equiv (planeEquiv i T).symm
  rw [restored,intersection_rank]
  exact (Submodule.finrank_mono inf_le_right).trans (Submodule.finrank_map_le _ P)

theorem put_back_le {U : Submodule K (Coord f)} {V : Submodule K (Coord s)}
    {P : Submodule K Γ(strict v T,⊤)} (h : constrained i T f s U V ≤ P) (a c : ℕ) :
    (both v T f s U V).map (putBack v T f s a c) ≤ P.map (restore i T f s a c) := by
  rintro _ ⟨t,m,rfl⟩
  refine ⟨(planeEquiv i T).symm t,h ?_,?_⟩
  · change planeEquiv i T ((planeEquiv i T).symm t) ∈ both v T f s U V
    rwa [LinearEquiv.apply_symm_apply]
  exact congrArg (putBack v T f s a c) ((planeEquiv i T).apply_symm_apply t)

end
end EPI.Incidence.Coble.TwoWeights.Disk
