import EPIPaperISexticOriginalCobleActualBalancedGammaNamedTwistFrames

/-! The literal homogeneous monomial X_i^n gives a section of the
same actual named O_Gamma(n). Its native chart value in the actual
binary coordinate frame is the n-th power of the pulled degree-zero
ordered ratio. This will identify the original tau and quotient maps
with the literal X²,Z², not merely chart polynomials of the right
degree. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite TopologicalSpace HomogeneousLocalization Scheme.Modules
open EPI.ActualNativePullbackSections EPI.ActualSignedProjPulledFrames
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev G := OriginalCobleActualStrictTransform K
private abbrev E := (originalCobleStrictTransformIsoSource K).hom
private abbrev S := Proj (grade K)
private abbrev X (i : Fin 2) : Poly K := MvPolynomial.X i
private abbrev D (i : Fin 2) := Proj.basicOpen (grade K) (X K i)
private abbrev hx (i : Fin 2) : X K i∈grade K 1 := MvPolynomial.isHomogeneous_X K i
private abbrev L (n : ℕ) := originalCobleActualBalancedGammaNamedLine K (n:ℤ)
private abbrev T (n : ℕ) := Proj.twistingSheaf (grade K) (n:ℤ)
private abbrev k (b : Bool) : Fin 2 := if b then 0 else 1
private abbrev Z (b : Bool) := originalCobleActualBalancedGammaAxisOpen K b
private def xpow (n : ℕ) (i : Fin 2) : grade K n :=
  ⟨(X K i)^n,by simpa only [Nat.nsmul_eq_mul,Nat.mul_one] using SetLike.pow_mem_graded n (hx K i)⟩

private def ratio (j i : Fin 2) : Γ(S K,D K j) :=
  Proj.awayToSection (grade K) (X K j) (TauCeti.MvPolynomial.awayXRatio (R := K) j i)
private def coeff (n : ℕ) (j i : Fin 2) : Γ(S K,D K j) :=
  Proj.awayToSection (grade K) (X K j)
    (Away.mk (grade K) (hx K j) n ((X K i)^n)
      (by simpa only [Nat.nsmul_eq_mul,Nat.mul_one] using (show (X K i)^n∈grade K n from (xpow K n i).property)))
private abbrev gen (n : ℕ) (j : Fin 2) :=
  Proj.twistingSheaf.epiThinChartGenerator (n:ℤ) (X K j) (hx K j) (D K j) le_rfl
private def top (n : ℕ) (i : Fin 2) : Γ(T K n,⊤) :=
  Proj.toTwistingSheaf (grade K) rfl ⊤ (xpow K n i)

omit [CharZero K] [IsAlgClosed K] in
private theorem square_coeff_pow (n : ℕ) (j i : Fin 2) :
    coeff K n j i=(ratio K j i)^n := by
  apply Subtype.ext
  funext p
  let _ := p.val.isPrime
  apply HomogeneousLocalization.val_injective _
  let W : p.val.asHomogeneousIdeal.toIdeal.primeCompl := ⟨X K j,p.property⟩
  have hC : ((ratio K j i).val p).val=Localization.mk (X K i) W := by
    unfold ratio
    rw [TauCeti.MvPolynomial.awayXRatio_def]
    simpa only [pow_one] using Proj.val_awayToSection_mk_apply (hx K j) 1 (X K i)
      (by simpa only [one_nsmul] using hx K i) p
  have hP : ((coeff K n j i).val p).val=Localization.mk ((X K i)^n) (W^n) :=
    Proj.val_awayToSection_mk_apply (hx K j) n ((X K i)^n)
      (by simpa only [Nat.nsmul_eq_mul,Nat.mul_one] using (show (X K i)^n∈grade K n from (xpow K n i).property)) p
  have hp := (congrArg HomogeneousLocalization.val
    (Proj.pow_apply (grade K) (ratio K j i) p n)).trans
    ((HomogeneousLocalization.val_pow _ _).trans ((congrArg (·^n) hC).trans
      (Localization.mk_pow n (X K i) W)))
  exact hP.trans hp.symm

omit [CharZero K] [IsAlgClosed K] in
private theorem top_restrict_frame (n : ℕ) (j i : Fin 2) :
    (T K n).presheaf.map (D K j).leTop.op (top K n i)=
      coeff K n j i • gen K n j := by
  have hRes : (T K n).presheaf.map (D K j).leTop.op (top K n i) =
      Proj.toTwistingSheaf (grade K) rfl (D K j) (xpow K n i) :=
    Proj.res_toTwistingSheaf rfl (D K j).leTop (xpow K n i)
  rw [hRes]
  apply Proj.twistingSheaf.ext
  intro x
  let _ := x.val.isPrime
  unfold coeff gen
  erw [Proj.twistingSheaf.smul_apply,Proj.toTwistingSheaf_apply_apply,Proj.val_awayToSection_mk_apply,
    Proj.twistingSheaf.epiThinChartGenerator_apply,Localization.mk_mul]
  apply Localization.mk_eq_mk_iff.mpr
  apply Localization.r_of_eq
  simp [mul_comm,xpow]

def originalCobleActualBalancedGammaNamedMonomialSection (n : ℕ) (i : Fin 2) :
    Γ(L K n,⊤) :=
  actualNativePullSectionLE (E K) (T K n) ⊤ ⊤ le_rfl (top K n i)

theorem original_Coble_actual_balanced_Gamma_named_monomial_chart_read
    (n : ℕ) (b : Bool) (i : Fin 2) (V : (G K).Opens) (hV : V≤Z K b) :
    (L K n).presheaf.map V.leTop.op (originalCobleActualBalancedGammaNamedMonomialSection K n i) =
      ((E K).appLE (D K (k b)) V hV (ratio K (k b) i))^n •
      (L K n).presheaf.map (homOfLE hV).op
        (originalCobleActualBalancedGammaNamedAxisSection K (n:ℤ) b) := by
  let p := E K
  let M := T K n
  let U := D K (k b)
  let N := L K n
  let F := top K n i
  let a := coeff K n (k b) i
  let s := gen K n (k b)
  have h₁ : N.presheaf.map V.leTop.op (originalCobleActualBalancedGammaNamedMonomialSection K n i) =
      actualNativePullSectionLE p M ⊤ V le_top F :=
    actualNativePullSectionLE_restrict_source p M ⊤ le_rfl V.leTop.le F
  have h₂ : actualNativePullSectionLE p M U V hV (M.presheaf.map U.leTop.op F) =
      actualNativePullSectionLE p M ⊤ V le_top F :=
    actualNativePullSectionLE_restrict_target p M U.leTop.le V hV F
  have h₃ : actualNativePullSectionLE p M U V hV (a • s) =
      p.appLE U V hV a • actualNativePullSectionLE p M U V hV s := by
    unfold actualNativePullSectionLE
    rw [actualNativePullSection_mul,Scheme.Modules.map_smul]
    rfl
  have hR : N.presheaf.map (homOfLE hV).op (originalCobleActualBalancedGammaNamedAxisSection K (n:ℤ) b)=
      actualNativePullSectionLE p M U V hV s :=
    actual_native_signed_model_factor_section_restrict (grade K) p (n:ℤ) (hx K (k b))
      (Z K b) le_rfl V hV
  have ha : p.appLE U V hV a=(p.appLE U V hV (ratio K (k b) i))^n :=
    (congrArg (p.appLE U V hV).hom (square_coeff_pow K n (k b) i)).trans (map_pow (p.appLE U V hV).hom _ _)
  exact h₁.trans (h₂.symm.trans
    ((congrArg (actualNativePullSectionLE p M U V hV) (top_restrict_frame K n (k b) i)).trans
      (h₃.trans (congrArg₂ (· • ·) ha hR.symm))))

end EPIPaperISexticProj.E0AlgebraicSpecialization
