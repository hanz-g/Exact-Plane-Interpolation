import EPIPlaneBranchFaithful
import EPIEllipticDetectRows

/-! The Hilbert function of the affine plane filtration on the curve, over the original coefficient field. -/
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

abbrev planePiece (K : Type u) [Field K] (d : ℕ) := restrictTotalDegree (Fin 2) K d

def planeMultiply (s : Bin K) (d : ℕ) :
    planePiece K d →ₗ[K] planePiece K (s.totalDegree+d) :=
  ((mulLeft K s).domRestrict _).codRestrict _ fun p =>
    (mem_restrictTotalDegree ..).mpr ((totalDegree_mul s p.val).trans
      (Nat.add_le_add_left ((mem_restrictTotalDegree ..).mp p.property) _))

theorem piece_rank (s : Bin K) (h : s ≠ 0) (d : ℕ) :
    finrank K (degreeSpace s (s.totalDegree+d) 0) + (d+1)*(d+2)/2 =
      (s.totalDegree+d+1)*(s.totalDegree+d+2)/2 := by
  let F := (res s).toLinearMap.domRestrict (planePiece K (s.totalDegree+d))
  have inj : Function.Injective (planeMultiply s d) :=
    fun _ _ e => Subtype.ext (mul_left_cancel₀ h (congrArg Subtype.val e))
  have eq : ker F = LinearMap.range (planeMultiply s d) := by
    ext p
    rw [LinearMap.mem_ker,LinearMap.mem_range]
    change res s p.val = 0 ↔ _
    rw [res_zero]
    constructor
    · rintro ⟨q,e⟩
      have u := (mem_restrictTotalDegree ..).mp p.property
      have a : q.totalDegree ≤ d := by
        by_cases b : q = 0
        · simp [b]
        rw [e,totalDegree_mul_of_isDomain h b] at u
        omega
      exact ⟨⟨q,(mem_restrictTotalDegree ..).mpr a⟩,Subtype.ext e.symm⟩
    rintro ⟨x,rfl⟩
    exact ⟨x.val,rfl⟩
  have t := F.finrank_range_add_finrank_ker
  rw [eq,finrank_range_of_inj inj] at t
  have a (i : ℕ) : finrank K (planePiece K i) = (i+1)*(i+2)/2 := by
    rw [planePiece,← (bounded K i).finrank_eq,lower_dimension,tri_formula]
  rw [a,a] at t
  rw [degreeSpace,ite_eq_left (Nat.zero_le _),Nat.sub_zero,← range_domRestrict]
  exact t

theorem piece_growth (h : s ≠ 0) (m d : ℕ) :
    finrank K (degreeSpace s (s.totalDegree+m+d) 0) =
    finrank K (degreeSpace s (s.totalDegree+m) 0) + s.totalDegree*d := by
  rw [Nat.add_assoc]
  have t := piece_rank s h (m+d)
  have e := piece_rank s h m
  have a (i : ℕ) : (i+d+1)*(i+d+2) =
      (i+1)*(i+2)+2*(i*d)+d*(d+3) := by ring
  have r : 2 ∣ d*(d+3) := by
    rcases Nat.even_or_odd d with u|u
    · exact dvd_mul_of_dvd_left u.two_dvd _
    exact dvd_mul_of_dvd_right ((u.add_odd (by decide : Odd 3)).two_dvd) _
  obtain ⟨w,f⟩ := r
  rw [← Nat.add_assoc s.totalDegree,a m,a (s.totalDegree+m),f,add_mul s.totalDegree m d,Nat.add_assoc s.totalDegree m d] at t
  simp only [Nat.add_mul_div_left _ _ (by decide : 0 < 2)] at t
  omega

end
end EPI.Incidence.Coble.SmoothingWithArcs
