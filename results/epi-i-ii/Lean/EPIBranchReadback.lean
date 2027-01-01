import EPISlowQuotientRows

/-! Read sections at a geometric branch after extending coefficients. -/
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

variable (V : Submodule K (Fin (n+1) → Coord s)) (ρ : Coord s →ₐ[K] PowerSeries S)

def branchRead : (S ⊗[K] V) →ₗ[S] (Fin (n+1) → PowerSeries S) :=
  LinearMap.pi fun i => ((ρ.toLinearMap.liftBaseChange S).comp
    ((LinearMap.proj i).comp ((TensorProduct.piRight K S S
      (fun _ : Fin (n+1) => Coord s)).toLinearMap.comp (V.subtype.baseChange S))))

theorem branchApply (x : V) (a : S) (i : Fin (n+1)) :
    branchRead V ρ (a ⊗ₜ[K] x) i = a • ρ (x.val i) := by
  simp [branchRead,TensorProduct.piRight_apply]

theorem branchInjective (h : Function.Injective (ρ.toLinearMap.liftBaseChange S)) :
    Function.Injective (branchRead V ρ) := by
  obtain ⟨g,e⟩ := V.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr V.subtype_injective)
  have w : Function.LeftInverse (g.baseChange S) (V.subtype.baseChange S) := by
    intro x
    rw [← LinearMap.comp_apply,← LinearMap.baseChange_comp,e,LinearMap.baseChange_id]
    rfl
  intro x y q
  apply w.injective
  apply (TensorProduct.piRight K S S (fun _ : Fin (n+1) => Coord s)).injective
  funext i
  apply h
  exact congrFun q i

end
end EPI.Incidence.Coble.SmoothingWithArcs
