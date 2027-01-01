import EPIEllipticRamifiedEmbedding

/-! Extract roots of units in the local field. -/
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

open MvPolynomial

theorem root_with_start [CharZero K] {V : PowerSeries K} (q : 0 < n)
    {a : K} (u : a ≠ 0) (p : a^n = PowerSeries.constantCoeff V) :
    ∃ w : PowerSeries K, PowerSeries.constantCoeff w = a ∧ w^n = V := by
  let F : Fin 1 → MvPolynomial (Fin 1) (PowerSeries K) :=
    fun _ => MvPolynomial.X 0 ^ n - MvPolynomial.C V
  have r (i : Fin 1) : MvPolynomial.map PowerSeries.constantCoeff (F i) =
      MvPolynomial.X (0 : Fin 1)^n - MvPolynomial.C (a^n) := by
    simp only [F,map_sub,map_pow,MvPolynomial.map_X,MvPolynomial.map_C,p]
  have t : OntoRows F (fun _ => a) := by
    intro y
    have h : (n:K)*a^(n-1) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr q.ne') (pow_ne_zero _ u)
    refine ⟨(y 0 / ((n:K)*a^(n-1))) • Pi.single 0 1,?_⟩
    funext i
    simp only [r,_root_.map_smul,Image.diff_at_basis,smul_eq_mul]
    simp only [map_sub,pderiv_pow,pderiv_C,pderiv_X,Pi.single_eq_same,mul_one,sub_zero,
      map_mul,map_natCast,map_pow,MvPolynomial.eval_X,mul_zero]
    rw [div_mul_cancel₀ _ h,Subsingleton.elim i 0]
  have b : ∀ i, MvPolynomial.eval (fun _ => a) (MvPolynomial.map PowerSeries.constantCoeff (F i)) = 0 :=
    fun i => by rw [r i,map_sub,map_pow,MvPolynomial.eval_X,MvPolynomial.eval_C,sub_self]
  obtain ⟨y,e,z⟩ := MarkedMeet.solve_rows t b
  refine ⟨y 0,congrFun e 0,?_⟩
  have h := z 0
  rwa [show F 0 = MvPolynomial.X 0 ^ n - MvPolynomial.C V by rfl,map_sub,sub_eq_zero,
    map_pow,MvPolynomial.eval_X,MvPolynomial.eval_C] at h

theorem series_root [CharZero K] [IsAlgClosed K] {V : PowerSeries K} (q : 0 < n)
    (p : IsUnit V) :
    ∃ w : PowerSeries K, IsUnit w ∧ w^n = V := by
  obtain ⟨a,h⟩ := IsAlgClosed.exists_pow_nat_eq (PowerSeries.constantCoeff V) q
  rw [PowerSeries.isUnit_iff_constantCoeff,isUnit_iff_ne_zero,← h] at p
  have u : a ≠ 0 := fun e => p (by rw [e,zero_pow q.ne'])
  obtain ⟨w,t,s⟩ := root_with_start q u h
  exact ⟨w,by rw [PowerSeries.isUnit_iff_constantCoeff,isUnit_iff_ne_zero,t]; exact u,s⟩

end
end EPI.Incidence.Coble.SmoothingWithArcs
