import EPIPlaneMarkedBezout
import EPIBranchReadback

/-! A highest nonzero coefficient after extension is a combination of highest coefficients before extension. -/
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

variable {V : Submodule K (Fin (n+1) → Coord s)}

open scoped Classical

theorem slice_zero {ι : Type*} (b : Basis ι K S)
    (a : Function.Injective (ρ.toLinearMap.liftBaseChange S))
    (x : S ⊗[K] V) (j : Fin (n+1)) (e : branchRead V ρ x j = 0) (i : ι) :
    ((TensorProduct.equivFinsuppOfBasisLeft b x) i).val j = 0 := by
  let L : V →ₗ[K] Coord s := (LinearMap.proj j).comp V.subtype
  have h (z : S ⊗[K] V) :
      ρ.toLinearMap.liftBaseChange S (L.baseChange S z) = branchRead V ρ z j := by
    induction z using TensorProduct.inductionOn with
    | tmul u y => rw [baseChange_tmul,liftBaseChange_tmul,branchApply];rfl
    | add _ _ p q => rw [map_add,map_add,p,q,map_add,Pi.add_apply]
  have t : L.baseChange S x = 0 := a (by rw [h,e,map_zero])
  have u (z : S ⊗[K] V) :
      L ((TensorProduct.equivFinsuppOfBasisLeft b z) i) =
      (TensorProduct.equivFinsuppOfBasisLeft b (L.baseChange S z)) i := by
    induction z using TensorProduct.inductionOn with
    | tmul a y => simp
    | add _ _ p q => simp only [map_add,Finsupp.add_apply,p,q]
  change L _ = 0
  rw [u,t,map_zero,Finsupp.zero_apply]

theorem descend_column (a : Function.Injective (ρ.toLinearMap.liftBaseChange S))
    (x : S ⊗[K] V) (j : Fin (n+1)) (e : ∀ l, j < l → branchRead V ρ x l = 0)
    (U : Submodule S (PowerSeries S))
    (h : ∀ y : V, (∀ l, j < l → y.val l = 0) → ρ (y.val j) ∈ U) :
    branchRead V ρ x j ∈ U := by
  let b := Module.Free.chooseBasis K S
  let c := TensorProduct.equivFinsuppOfBasisLeft b x
  have t : c.sum (fun i y => b i ⊗ₜ[K] y) = x :=
    (TensorProduct.equivFinsuppOfBasisLeft_symm_apply b c).symm.trans
      ((TensorProduct.equivFinsuppOfBasisLeft b).symm_apply_apply x)
  rw [← t,Finsupp.sum,map_sum,Finset.sum_apply]
  exact U.sum_mem (fun i _ => by
    rw [branchApply]
    exact U.smul_mem _ (h (c i) fun l p => slice_zero b a x l (e l p) i))

end
end EPI.Incidence.Coble.SmoothingWithArcs
