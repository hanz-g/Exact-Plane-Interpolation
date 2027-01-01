import EPIPlaneBranchDomain

/-! Two coordinates and one nonzero relation after extension of the ground field. -/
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

def planeMap (S : Type u) [Field S] [Algebra K S] (s : Bin K) :
    Bin S →ₐ[S] (S ⊗[K] Coord s) :=
  MvPolynomial.aeval (fun j => (1:S) ⊗ₜ[K] res s (MvPolynomial.X j))

theorem planeMap_apply (S : Type u) [Field S] [Algebra K S] (s p : Bin K) :
    planeMap S s (MvPolynomial.map (algebraMap K S) p) = (1:S) ⊗ₜ[K] res s p := by
  let g : Coord s →ₐ[K] (S ⊗[K] Coord s) := Algebra.TensorProduct.includeRight
  have e : MvPolynomial.aeval (R:=K)
      (fun j => (1:S) ⊗ₜ[K] res s (MvPolynomial.X j)) = g.comp (res s) := by
    ext i
    rw [MvPolynomial.aeval_X]
    rfl
  rw [planeMap,MvPolynomial.aeval_map_algebraMap,e]
  rfl

theorem planeMap_surjective (S : Type u) [Field S] [Algebra K S] (s : Bin K) :
    Function.Surjective (planeMap S s) := by
  intro y
  induction y using TensorProduct.inductionOn with
  | tmul a b =>
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (ideal s) b
    refine ⟨a • MvPolynomial.map (algebraMap K S) x,?_⟩
    rw [_root_.map_smul,planeMap_apply,TensorProduct.smul_tmul',smul_eq_mul,mul_one]
  | add x y a b =>
    obtain ⟨p,rfl⟩ := a
    obtain ⟨q,rfl⟩ := b
    exact ⟨p+q,map_add _ _ _⟩

theorem planeMap_relation (S : Type u) [Field S] [Algebra K S] (s : Bin K) :
    planeMap S s (MvPolynomial.map (algebraMap K S) s) = 0 := by
  rw [planeMap_apply,show res s s = 0 from res_zero.mpr (dvd_refl _),TensorProduct.tmul_zero]

end
end EPI.Incidence.Coble.SmoothingWithArcs
