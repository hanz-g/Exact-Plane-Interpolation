import EPIPaperISexticOriginalCobleActualGammaBinaryAxisUnits

/-! On the same original binary source coordinate chart, the actual
degree-six coefficients and the actual homogeneous form ratio satisfy
A_j·(A_i/A_j)=A_i on every common subopen. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite HomogeneousLocalization
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]
private abbrev S := Proj (grade K)
private abbrev X (a : Fin 2) := (MvPolynomial.X a : Poly K)
private abbrev B (a : Fin 2) := Proj.basicOpen (grade K) (X K a)
private abbrev U (j : Fin 3) := Proj.basicOpen (grade K) (forms K j)

abbrev originalCobleGammaSourceFormRatioOnSubopen (j i : Fin 3)
    (V : (S K).Opens) (hj : V ≤ U K j) : Γ(S K,V) :=
  (S K).presheaf.map (homOfLE hj).op
    (Proj.awayToSection (grade K) (forms K j) (formRatio K j i))

private theorem oldBinaryAxisRatio_frac {R : Type u} [CommRing R] {N : Submonoid R}
    (s t : N) (a : R) :
    Localization.mk (t : R) (s^6) * Localization.mk a t = Localization.mk a (s^6) := by
  rw [Localization.mk_mul]
  apply Localization.mk_eq_mk_iff.mpr
  apply Localization.r_of_eq
  change (s : R)^6 * ((t : R) * a) = ((s : R)^6 * (t : R)) * a
  ring

theorem originalCobleGammaBinaryAxis_actual_ratio (a : Fin 2) (j i : Fin 3)
    (V : (S K).Opens) (ha : V ≤ B K a) (hj : V ≤ U K j) :
    let Bj := originalCobleGammaBinaryHomogeneousCoeff K a 6 (forms K j) (forms_grade K j) V ha
    let Bi := originalCobleGammaBinaryHomogeneousCoeff K a 6 (forms K i) (forms_grade K i) V ha
    Bj * originalCobleGammaSourceFormRatioOnSubopen K j i V hj = Bi := by
  let Bj := originalCobleGammaBinaryHomogeneousCoeff K a 6 (forms K j) (forms_grade K j) V ha
  let Bi := originalCobleGammaBinaryHomogeneousCoeff K a 6 (forms K i) (forms_grade K i) V ha
  let r := originalCobleGammaSourceFormRatioOnSubopen K j i V hj
  change Bj * r = Bi
  apply Proj.ext
  funext x
  apply HomogeneousLocalization.val_injective
  let _ := x.val.isPrime
  let z : B K a := ⟨x.val,ha x.property⟩
  let y : U K j := ⟨x.val,hj x.property⟩
  let N := x.val.asHomogeneousIdeal.toIdeal.primeCompl
  let s : N := ⟨X K a,z.property⟩
  let t : N := ⟨forms K j,y.property⟩
  let Q := Localization N
  have hx : X K a ∈ grade K 1 :=
    (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X K a)
  have hv (k : Fin 3) :
      ((originalCobleGammaBinaryHomogeneousCoeff K a 6 (forms K k) (forms_grade K k) V ha).val x).val =
        (Localization.mk (forms K k) (s^6) : Q) := by
    have hk : forms K k ∈ grade K (6 • (1 : ℕ)) := by
      simpa only [Nat.nsmul_eq_mul,Nat.mul_one] using forms_grade K k
    change ((Proj.awayToSection (grade K) (X K a)
      (Away.mk (grade K) hx 6 (forms K k) hk)).val z).val = _
    exact Proj.val_awayToSection_mk_apply hx 6 (forms K k) hk z
  have hr : (r.val x).val = (Localization.mk (forms K i) t : Q) := by
    change ((Proj.awayToSection (grade K) (forms K j) (formRatio K j i)).val y).val = _
    simpa only [formRatio,pow_one] using
      (Proj.val_awayToSection_mk_apply (𝒜 := grade K) (forms_grade K j) 1
        (forms K i) (by simpa only [one_nsmul] using forms_grade K i) y)
  calc
    _ = (Bj.val x).val * (r.val x).val :=
      (congrArg HomogeneousLocalization.val (Proj.mul_apply (grade K) Bj r x)).trans
        (HomogeneousLocalization.val_mul _ _)
    _ = (Localization.mk (forms K j) (s^6) : Q) * Localization.mk (forms K i) t :=
      congrArg₂ (· * ·) (hv j) hr
    _ = Localization.mk (forms K i) (s^6) := oldBinaryAxisRatio_frac s t (forms K i)
    _ = _ := (hv i).symm

end EPIPaperISexticProj.E0AlgebraicSpecialization
