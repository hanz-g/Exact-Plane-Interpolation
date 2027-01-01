import EPIPaperISexticOriginalCobleDVRSecondAxisEulerCoframe
import EPIPaperICobleSecondNativeExceptionalRatioCocycle

/-! The two actual Euler pencil rows have common scale y² on the
finite/reciprocal overlap. The true affine lifts x,y need only be
inverse on the actual centre quotient, not in the ambient ring. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev B (U : (Y K v).affineOpens) := Γ(Y K v,U.val)
private abbrev I (U : (Y K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U

theorem originalCobleDVRSecond_axis_Euler_pencil_common_scale_mod_square
    (U : (Y K v).affineOpens) (τ ĝ g x y : B K v U)
    (hτ : τ∈I K v U) (hg : g∈I K v U) (hxy : x*y-1∈I K v U)
    (hĝ : ĝ-(y^4*g+y^2*τ)∈(I K v U)^2) :
    (x^2*ĝ-τ)-y^2*g∈(I K v U)^2 ∧
      ĝ-y^2*(τ+y^2*g)∈(I K v U)^2 ∧
      IsUnit (Ideal.Quotient.mk (I K v U) (y^2)) := by
  let J := I K v U
  let Q := Ideal.Quotient.mk J
  have hm : x^2*y^2-1∈J := by
    have h : (x*y+1)*(x*y-1)=x^2*y^2-1 := by ring
    exact (congrArg (fun z : B K v U => z∈J) h).mp (J.mul_mem_left _ hxy)
  have hs : y^2*g+τ∈J := J.add_mem (J.mul_mem_left _ hg) hτ
  have hprod : (x^2*y^2-1)*(y^2*g+τ)∈J^2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul hm hs
  have hL : (x^2*ĝ-τ)-y^2*g =
      x^2*(ĝ-(y^4*g+y^2*τ))+(x^2*y^2-1)*(y^2*g+τ) := by ring
  have hM : ĝ-y^2*(τ+y^2*g) = ĝ-(y^4*g+y^2*τ) := by ring
  have hz : Q (x*y-1)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr hxy
  have hq : Q x*Q y=1 := by
    rw [map_sub,map_mul,map_one] at hz
    exact sub_eq_zero.mp hz
  have hu : IsUnit (Q y) := isUnit_iff_exists_inv.mpr ⟨Q x,(mul_comm _ _).trans hq⟩
  exact ⟨(congrArg (fun z : B K v U => z∈J^2) hL).mpr ((J^2).add_mem
      ((J^2).mul_mem_left _ hĝ) hprod),
    (congrArg (fun z : B K v U => z∈J^2) hM).mpr hĝ,
    (congrArg IsUnit (map_pow Q y 2)).mpr (hu.pow 2)⟩

theorem originalCobleDVRSecond_axis_Euler_actual_native_ratio_agrees
    (U : (Y K v).affineOpens) (τ ĝ g x y : B K v U)
    (t s z z' : actualReesIndex (I K v U))
    (ht : t.val=g) (hs : s.val=x^2*ĝ-τ) (hz : z.val=τ+y^2*g) (hz' : z'.val=ĝ)
    (hτ : τ∈I K v U) (hg : g∈I K v U) (hxy : x*y-1∈I K v U)
    (hĝ : ĝ-(y^4*g+y^2*τ)∈(I K v U)^2) :
    let J := I K v U
    nativeExceptionalOverlapRight J t s (nativeExceptionalChartQuotient J s (reesChartRatio J s z')) =
      nativeExceptionalOverlapLeft J t s (nativeExceptionalChartQuotient J t (reesChartRatio J t z)) := by
  obtain ⟨hL,hM,_⟩ :=
    originalCobleDVRSecond_axis_Euler_pencil_common_scale_mod_square K v U τ ĝ g x y hτ hg hxy hĝ
  let J := I K v U
  have h₀ : s.val-y^2*t.val∈J^2 :=
    (congrArg (fun z : B K v U => z∈J^2) (congrArg₂ (fun a b => a-y^2*b) hs ht)).mpr hL
  have h₁ : z'.val-y^2*z.val∈J^2 :=
    (congrArg (fun z : B K v U => z∈J^2) (congrArg₂ (fun a b => a-y^2*b) hz' hz)).mpr hM
  exact cobleSecondNativeExceptionalOverlap_ratio_unchanged_by_two_row_common_scale J t s z z' (y^2) h₀ h₁

end EPIPaperISexticProj.E0AlgebraicSpecialization
