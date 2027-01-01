import EPIPaperISexticOriginalCobleOppositeRectangleWeights
import EPIPaperISexticOriginalCobleFiveRosterCovariance

/-! Paper I §13.6: exact covariance of each native opposite weighted row on a rectangle monomial
in the original marked five-orbit roster. The phase is separated into its column weight i+2j and
its row jet order ℓ+2ν. Vanishing binomial cases are kept, not discarded by dividing a zero
coefficient. This is the unshifted rectangle; the z^{-varpi} shift remains a separate exact
comparison. No rank computation. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj Polynomial
open EPIPaperI.CobleWBranchSeries EPI.ProductTwistCoefficientBox
open scoped Polynomial
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

def originalCobleRectangleUnshiftedCharacter {h p : ℕ} (a : Grid h p) : Fin 5 :=
  ⟨(a.1.val+2*a.2.val)%5,Nat.mod_lt _ (by decide)⟩

theorem original_Coble_five_rotation_pow_mod (j : Fin 5) (n : ℕ) :
    (originalCobleFiveRotation K j)^n=(originalCobleFiveRotation K j)^(n%5) := by
  calc
    _ = (originalCobleFiveRotation K j)^(n%5+5*(n/5)) :=
      congrArg (fun k : ℕ => (originalCobleFiveRotation K j)^k) (Nat.mod_add_div n 5).symm
    _ = _ := by rw [pow_add,pow_mul,original_Coble_five_rotation_pow K,one_pow,mul_one]

theorem original_Coble_five_rectangle_weight_monomial_covariance
    (h p u : ℕ) (a : Grid h p) (b : Bool) (i : Fin 2) (j : Fin 5)
    (r : Σ ν : Fin (p+1), Fin (u-2*ν.val)) :
    originalCobleRectangleWeightRowsLinear K p u
      (originalCobleRectangleMonomial K a.1.val a.2.val) ((b,(i,j)),r) =
      ((originalCobleFiveRotation K j)^(r.2.val+2*r.1.val))⁻¹ *
        (originalCobleFiveRotation K j)^(originalCobleRectangleUnshiftedCharacter a).val *
        originalCobleRectangleWeightRowsLinear K p u
          (originalCobleRectangleMonomial K a.1.val a.2.val) ((b,(i,0)),r) := by
  let ρ := originalCobleFiveRotation K j
  let A := originalCobleEulerAllBranchParameter K (b,(i,0))
  let n := a.1.val+2*(a.2.val-r.1.val)
  let q := r.2.val+2*r.1.val
  have hρ : ρ≠0 := original_Coble_five_rotation_ne_zero K j
  have hparam : originalCobleEulerAllBranchParameter K (b,(i,j))=ρ*A := by
    change originalCobleEulerAllBranchParameter K (b,(i,j))=
      originalCobleFiveRotation K j*originalCobleEulerAllBranchParameter K (b,(i,0))
    rw [original_Coble_five_branch_rotation K,original_Coble_five_representative_eq_branch_zero K]
  rw [original_Coble_rectangle_monomial_weight_entry K h p u a ((b,(i,j)),r),
    original_Coble_rectangle_monomial_weight_entry K h p u a ((b,(i,0)),r),hparam]
  change (a.2.val.choose r.1.val : K)*(n.choose r.2.val : K)*(-(ρ*A))^(n-r.2.val) =
    (ρ^q)⁻¹*ρ^((a.1.val+2*a.2.val)%5)*
      ((a.2.val.choose r.1.val : K)*(n.choose r.2.val : K)*(-A)^(n-r.2.val))
  by_cases hv : r.1.val≤a.2.val
  · by_cases hl : r.2.val≤n
    · have hl' : r.2.val≤a.1.val+2*(a.2.val-r.1.val) := hl
      have he : n-r.2.val+q=a.1.val+2*a.2.val := by
        change a.1.val+2*(a.2.val-r.1.val)-r.2.val+(r.2.val+2*r.1.val)=_
        omega
      have hp : ρ^(n-r.2.val)=ρ^(a.1.val+2*a.2.val)/ρ^q :=
        (eq_div_iff (pow_ne_zero _ hρ)).2 (by rw [←pow_add,he])
      have hm : ρ^(a.1.val+2*a.2.val)=ρ^((a.1.val+2*a.2.val)%5) :=
        original_Coble_five_rotation_pow_mod K j _
      rw [show -(ρ*A)=ρ*(-A) by ring,mul_pow,hp,hm,div_eq_mul_inv]
      ring
    · have hz : n.choose r.2.val=0 := Nat.choose_eq_zero_of_lt (by omega)
      simp only [hz,Nat.cast_zero,mul_zero,zero_mul]
  · have hz : a.2.val.choose r.1.val=0 := Nat.choose_eq_zero_of_lt (by omega)
    simp only [hz,Nat.cast_zero,mul_zero,zero_mul]

end EPIPaperISexticProj.E0AlgebraicSpecialization
