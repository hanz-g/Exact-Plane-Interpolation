import EPIBranchReadback
import EPIEllipticFrameEmbedding

/-! Existence of local representatives suffices. No linear or injective choice of representatives is assumed. -/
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
variable {n o i j : ℕ} {S : Type*} [Field S]

variable [Algebra K S]

theorem projectedBound {V : Submodule K (Fin (n+1) → Coord s)} [FiniteDimensional K V]
    {ρ : Coord s →ₐ[K] PowerSeries S}
    {T : Type*} [AddCommGroup T] [Module S T]
    (M : (Fin (n+1) → PowerSeries S) →ₗ[S] T)
    (h : Function.Injective (M.comp (branchRead V ρ)))
    {U : Type*} [AddCommGroup U] [Module S U] [FiniteDimensional S U]
    (L : U →ₗ[S] T)
    (e : ∀ x : V, ∃ y : U, L y = M (fun i => ρ (x.val i))) :
    finrank K V ≤ finrank S U := by
  let b := finBasis K V
  let Z := M.comp (branchRead V ρ)
  choose y f using fun i => e (b i)
  have eq : L ∘ y = Z ∘ (b.baseChange S) := by
    funext i
    have q : branchRead V ρ ((b.baseChange S) i) = fun j => ρ ((b i).val j) := by
      funext j
      rw [Basis.baseChange_apply,branchApply,one_smul]
    unfold Z
    rw [Function.comp_apply,f,Function.comp_apply,LinearMap.comp_apply,q]
  have r : LinearIndependent S y := by
    apply LinearIndependent.of_comp L
    rw [eq]
    exact (b.baseChange S).linearIndependent.map' Z (LinearMap.ker_eq_bot.mpr h)
  simpa using r.fintype_card_le_finrank

theorem branchBound {V : Submodule K (Fin (n+1) → Coord s)} [FiniteDimensional K V]
    {ρ : Coord s →ₐ[K] PowerSeries S} (h : Function.Injective (ρ.toLinearMap.liftBaseChange S))
    {a g : PowerSeries (PowerSeries S)} (w : LocalChange a g)
    {U : Type*} [AddCommGroup U] [Module S U] [FiniteDimensional S U]
    (L : U →ₗ[S] (Fin (n+1) → PowerSeries S))
    (e : ∀ x : V, ∃ y : U, L y = pullFrame n a g (fun i => ρ (x.val i))) :
    finrank K V ≤ finrank S U :=
  projectedBound (V:=V) (ρ:=ρ) (pullFrame n a g)
    ((w.injective n).comp (branchInjective V ρ h)) L e

end
end EPI.Incidence.Coble.SmoothingWithArcs
