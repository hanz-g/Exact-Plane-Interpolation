import EPIPlaneBranchFaithful

/-! Independent target series at a transverse intersection of two plane polynomials. -/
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

open EPI.Incidence.Coble.MarkedMeet
variable {u : Fin 2 → K}

theorem solve_minor {A B C D : K} (n : C*B ≠ D*A) (x y : K) :
    ∃ v w : K, v*A+w*B=x ∧ v*C+w*D=y := by
  have h := sub_ne_zero.mpr n
  refine ⟨(B*y-D*x)/(C*B-D*A),(C*x-A*y)/(C*B-D*A),?_,?_⟩ <;>
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_eq_iff h] <;> ring

theorem arbitrary_targets (a : ¬ FastSmooth.Tangent u f s) (x y : K) :
    ∃ t, Image.diff u f t = x ∧ Image.diff u s t = y := by
  unfold FastSmooth.Tangent at a
  push Not at a
  obtain ⟨i,j,h⟩ := a
  obtain ⟨b,c,p,q⟩ := solve_minor h x y
  refine ⟨b • Pi.single i 1 + c • Pi.single j 1,?_⟩
  simp only [map_add,_root_.map_smul,smul_eq_mul,Image.diff_at_basis,p,q,and_self]

def localEquation (s : Bin K) (w : PowerSeries K) : Bin (PowerSeries K) :=
  MvPolynomial.map PowerSeries.C s - MvPolynomial.C w

theorem local_reduce {x : PowerSeries K} (p : PowerSeries.constantCoeff x = 0) (s : Bin K) :
    MvPolynomial.map PowerSeries.constantCoeff (localEquation s x) = s := by
  rw [localEquation,map_sub,MvPolynomial.map_map,MvPolynomial.map_C,
    PowerSeries.constantCoeff_comp_C,MvPolynomial.map_id,p,map_zero,sub_zero]

end
end EPI.Incidence.Coble.SmoothingWithArcs
