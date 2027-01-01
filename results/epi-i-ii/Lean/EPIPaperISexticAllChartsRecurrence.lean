import EPIPaperISexticLiteralChartCore

/-! Paper I §13.6 actual two monomial-reduction rules on each sextic chart.
The remaining span proof must expand actual homogeneous polynomial numerators. -/
noncomputable section
open HomogeneousLocalization
namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra

variable (K : Type*) [Field K]

abbrev sixNumerator (n : ℕ) := grade K (n • (6 : ℕ))

def sixFrac (i : Fin 3) (n : ℕ) (p : Poly K) (hp : p ∈ sixNumerator K n) :
    FormChart K i := Away.mk (grade K) (forms_grade K i) n p hp

theorem sixFrac_mul_one (i : Fin 3) (n : ℕ)
    {p q : Poly K} (hp : p ∈ sixNumerator K 1) (hq : q ∈ sixNumerator K n)
    (hpq : p*q ∈ sixNumerator K (n+1)) :
    sixFrac K i (n+1) (p*q) hpq = sixFrac K i 1 p hp * sixFrac K i n q hq := by
  apply val_injective
  simp only [sixFrac, val_mul, Away.val_mk, Localization.mk_mul]
  have hd :
      (⟨(forms K i) ^ (n+1), n+1, rfl⟩ : Submonoid.powers (forms K i)) =
        ⟨(forms K i)^1, 1, rfl⟩ * ⟨(forms K i)^n, n, rfl⟩ := by
    apply Subtype.ext
    change (forms K i)^(n+1) = (forms K i)^1 * (forms K i)^n
    rw [Nat.add_comm n 1, pow_add]
  rw [hd]

theorem sixFrac_sub (i : Fin 3) (n : ℕ) {p q : Poly K}
    (hp : p ∈ sixNumerator K n) (hq : q ∈ sixNumerator K n)
    (hsub : p-q ∈ sixNumerator K n) :
    sixFrac K i n (p-q) hsub = sixFrac K i n p hp - sixFrac K i n q hq := by
  exact (Away.mkLinearMap (𝒜 := grade K) (forms_grade K i) n).map_sub ⟨p,hp⟩ ⟨q,hq⟩

theorem sixFrac_smul (i : Fin 3) (n : ℕ) (r : K)
    {p : Poly K} (hp : p ∈ sixNumerator K n) (hrp : r • p ∈ sixNumerator K n) :
    sixFrac K i n (r • p) hrp = r • sixFrac K i n p hp := by
  exact (Away.mkLinearMap (𝒜 := grade K) (forms_grade K i) n).map_smul r ⟨p,hp⟩

def sixMonomial (a b : ℕ) : Poly K := (coordX K)^a * (coordZ K)^b

theorem sixMonomial_grade (n a b : ℕ) (h : a+b = 6*n) :
    sixMonomial K a b ∈ sixNumerator K n := by
  have hx : coordX K ∈ grade K 1 :=
    (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X K 0)
  have hz : coordZ K ∈ grade K 1 :=
    (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X K 1)
  have h0 : sixMonomial K a b ∈ grade K (a • (1 : ℕ) + b • (1 : ℕ)) :=
    SetLike.mul_mem_graded (SetLike.pow_mem_graded a hx) (SetLike.pow_mem_graded b hz)
  have he : a • (1 : ℕ) + b • (1 : ℕ) = n • (6 : ℕ) := by
    change a * (1 : ℕ) + b * (1 : ℕ) = n * (6 : ℕ)
    exact Eq.trans (congrArg₂ Nat.add (Nat.mul_one a) (Nat.mul_one b))
      (Eq.trans h (Nat.mul_comm 6 n))
  change sixMonomial K a b ∈ grade K (n • (6 : ℕ))
  exact he ▸ h0

def sixMonomialFrac (i : Fin 3) (n a b : ℕ) (h : a+b=6*n) : FormChart K i :=
  sixFrac K i n (sixMonomial K a b) (sixMonomial_grade K n a b h)

theorem sixMonomial_X_reducer (a b : ℕ) :
    sixMonomial K (a+7) b =
      formB K * sixMonomial K (a+1) b - formA K * sixMonomial K a (b+1) := by
  calc
    _ = sixMonomial K a b * (coordX K)^7 := by
      simp only [sixMonomial,pow_add]; ring
    _ = _ := by
      rw [x_seventh]
      simp only [sixMonomial,pow_add,pow_one]; ring

theorem sixMonomial_Z_reducer (a b : ℕ) :
    sixMonomial K a (b+9) =
      formC K * sixMonomial K a (b+3) -
        formA K * ((89 : K) • sixMonomial K (a+3) b) := by
  calc
    _ = sixMonomial K a b * (coordZ K)^9 := by
      simp only [sixMonomial,pow_add]; ring
    _ = _ := by
      rw [z_ninth]
      simp only [sixMonomial,pow_add,Algebra.smul_def,MvPolynomial.algebraMap_eq]; ring

/-- Direct multiplication/subtraction readback at the fixed literal denominator.
This lemma does not divide by F_i in the homogeneous ambient ring. -/
theorem sixFrac_reduce_pair (i j l : Fin 3) (n : ℕ) {u p q : Poly K}
    (hu : u ∈ sixNumerator K (n+1)) (hp : p ∈ sixNumerator K n) (hq : q ∈ sixNumerator K n)
    (h : u = forms K j * p - forms K l * q) :
    sixFrac K i (n+1) u hu =
      literalPullback K i (literalTargetRatio K i j) * sixFrac K i n p hp -
        literalPullback K i (literalTargetRatio K i l) * sixFrac K i n q hq := by
  have hj : forms K j ∈ sixNumerator K 1 := by simpa only [sixNumerator,one_smul] using forms_grade K j
  have hl : forms K l ∈ sixNumerator K 1 := by simpa only [sixNumerator,one_smul] using forms_grade K l
  have hdeg : (6 : ℕ) + n • (6 : ℕ) = (n+1) • (6 : ℕ) := by
    change (6 : ℕ) + n * 6 = (n+1) * 6
    have hmul : (n+1) * 6 = n * 6 + 6 :=
      Eq.trans (Nat.mul_comm (n+1) 6)
        (Eq.trans (Nat.mul_add_one 6 n)
          (congrArg (fun z : ℕ => z + 6) (Nat.mul_comm 6 n)))
    exact Eq.trans (Nat.add_comm 6 (n*6)) (Eq.symm hmul)
  have hjp : forms K j * p ∈ sixNumerator K (n+1) := by
    have h0 : forms K j * p ∈ grade K ((6 : ℕ) + n • (6 : ℕ)) :=
      SetLike.mul_mem_graded (forms_grade K j) (show p ∈ grade K (n • (6 : ℕ)) from hp)
    change forms K j * p ∈ grade K ((n+1) • (6 : ℕ))
    exact hdeg ▸ h0
  have hlq : forms K l * q ∈ sixNumerator K (n+1) := by
    have h0 : forms K l * q ∈ grade K ((6 : ℕ) + n • (6 : ℕ)) :=
      SetLike.mul_mem_graded (forms_grade K l) (show q ∈ grade K (n • (6 : ℕ)) from hq)
    change forms K l * q ∈ grade K ((n+1) • (6 : ℕ))
    exact hdeg ▸ h0
  have h₁ : sixFrac K i 1 (forms K j) hj = formRatio K i j := rfl
  have h₂ : sixFrac K i 1 (forms K l) hl = formRatio K i l := rfl
  subst u
  exact Eq.trans (sixFrac_sub K i (n+1) hjp hlq hu) (by
    rw [sixFrac_mul_one K i n hj hp hjp, sixFrac_mul_one K i n hl hq hlq, h₁, h₂,
      literalPullback_ratio_exact, literalPullback_ratio_exact])

theorem sixMonomialFrac_X_reduce (i : Fin 3) (n a b : ℕ)
    (h : (a+7)+b=6*(n+1)) :
    sixMonomialFrac K i (n+1) (a+7) b h =
      literalPullback K i (literalTargetRatio K i 1) *
        sixMonomialFrac K i n (a+1) b (by omega) -
      literalPullback K i (literalTargetRatio K i 0) *
        sixMonomialFrac K i n a (b+1) (by omega) := by
  apply sixFrac_reduce_pair
  simpa only [forms_1, forms_0] using sixMonomial_X_reducer K a b

theorem sixMonomialFrac_Z_reduce (i : Fin 3) (n a b : ℕ)
    (h : a+(b+9)=6*(n+1)) :
    sixMonomialFrac K i (n+1) a (b+9) h =
      literalPullback K i (literalTargetRatio K i 2) *
        sixMonomialFrac K i n a (b+3) (by omega) -
      literalPullback K i (literalTargetRatio K i 0) *
        ((89 : K) • sixMonomialFrac K i n (a+3) b (by omega)) := by
  have hq := sixMonomial_grade K n (a+3) b (by omega)
  have hq' := (sixNumerator K n).smul_mem (89 : K) hq
  change sixFrac K i (n+1) (sixMonomial K a (b+9)) _ =
    literalPullback K i (literalTargetRatio K i 2) * sixFrac K i n (sixMonomial K a (b+3)) _ -
    literalPullback K i (literalTargetRatio K i 0) * ((89 : K) • sixFrac K i n _ hq)
  rw [← sixFrac_smul K i n 89 hq hq']
  apply sixFrac_reduce_pair
  simpa only [forms_2, forms_0] using sixMonomial_Z_reducer K a b
end EPIPaperISexticProj
