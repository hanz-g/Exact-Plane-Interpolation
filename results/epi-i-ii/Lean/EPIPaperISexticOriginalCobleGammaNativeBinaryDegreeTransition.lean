import EPIPaperISexticOriginalCobleActualGammaBinaryAxisUnits

/-! Evaluate a single literal homogeneous form on both physical binary
axes of the original Γ. Changing the denominator from Z to X multiplies
the section by (Z/X)^n on their same actual overlap. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory HomogeneousLocalization
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]
private abbrev S := Proj (grade K)
private abbrev X (i : Fin 2) : Poly K := MvPolynomial.X i
private abbrev D (i : Fin 2) := Proj.basicOpen (grade K) (X K i)
private theorem xGrade (i : Fin 2) : X K i ∈ grade K 1 :=
  (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X _ _)

private theorem denominator_degree {R : Type u} [CommRing R] {M : Submonoid R}
    (x z : M) (n : ℕ) (F : R) :
    Localization.mk F (x^n) =
      (Localization.mk (z : R) x)^n * Localization.mk F (z^n) := by
  rw [Localization.mk_pow,Localization.mk_mul]
  apply Localization.mk_eq_mk_iff.mpr
  apply Localization.r_of_eq
  change ((x : R)^n*(z : R)^n)*F = (x : R)^n*((z : R)^n*F)
  ring

theorem originalCobleGammaBinary_actual_degree_transition
    (n : ℕ) (F : Poly K) (hF : F∈grade K n) (V : (S K).Opens)
    (hX : V≤D K 0) (hZ : V≤D K 1) :
    let x := originalCobleGammaBinaryHomogeneousCoeff K 0 1 (X K 1) (xGrade K 1) V hX
    let F₀ := originalCobleGammaBinaryHomogeneousCoeff K 1 n F hF V hZ
    let F₁ := originalCobleGammaBinaryHomogeneousCoeff K 0 n F hF V hX
    F₁=x^n*F₀ := by
  let r := originalCobleGammaBinaryHomogeneousCoeff K 0 1 (X K 1) (xGrade K 1) V hX
  let F₀ := originalCobleGammaBinaryHomogeneousCoeff K 1 n F hF V hZ
  let F₁ := originalCobleGammaBinaryHomogeneousCoeff K 0 n F hF V hX
  change F₁=r^n*F₀
  apply Proj.ext
  funext t
  apply HomogeneousLocalization.val_injective
  let _ := t.val.isPrime
  let N := t.val.asHomogeneousIdeal.toIdeal.primeCompl
  let x : N := ⟨X K 0,hX t.property⟩
  let z : N := ⟨X K 1,hZ t.property⟩
  have native_axis_val (i : Fin 2) (m : ℕ) (H : Poly K) (hh : H∈grade K m)
      (hV : V≤D K i) :
      ((originalCobleGammaBinaryHomogeneousCoeff K i m H hh V hV).val t).val =
        (Localization.mk H ((⟨X K i,hV t.property⟩ : N)^m) : Localization N) := by
    let u : D K i := ⟨t.val,hV t.property⟩
    have hh' : H ∈ grade K (m • (1 : ℕ)) := by
      simpa only [Nat.nsmul_eq_mul,Nat.mul_one] using hh
    change ((Proj.awayToSection (grade K) (X K i)
      (Away.mk (grade K) (xGrade K i) m H hh')).val u).val = _
    exact Proj.val_awayToSection_mk_apply (xGrade K i) m H hh' u
  have hR : (r.val t).val = Localization.mk (z : Poly K) x := by
    simpa only [pow_one] using native_axis_val 0 1 (X K 1) (xGrade K 1) hX
  have hR' : ((r^n).val t).val = (Localization.mk (z : Poly K) x)^n :=
    (congrArg HomogeneousLocalization.val (Proj.pow_apply (grade K) r t n)).trans
      ((HomogeneousLocalization.val_pow _ _).trans (congrArg (·^n) hR))
  calc
    _ = Localization.mk F (x^n) := native_axis_val 0 n F hF hX
    _ = (Localization.mk (z : Poly K) x)^n * Localization.mk F (z^n) := denominator_degree x z n F
    _ = ((r^n).val t).val*(F₀.val t).val :=
      congrArg₂ (· * ·) hR'.symm (native_axis_val 1 n F hF hZ).symm
    _ = _ := ((congrArg HomogeneousLocalization.val (Proj.mul_apply (grade K) (r^n) F₀ t)).trans
      (HomogeneousLocalization.val_mul _ _)).symm

end EPIPaperISexticProj.E0AlgebraicSpecialization
