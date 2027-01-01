import EPIThinProjTwistLocalFrame
import EPIPaperISexticOriginalImplicitEquation

/-! The chosen cubic and the original sextic use the same actual
degree-six twisting module. On each standard chart the quadratic
power of the cubic coefficient is exactly the coefficient of the
squared homogeneous numerator, without independent chart scalars. -/
noncomputable section
namespace EPIPaperISexticProj
open AlgebraicGeometry CategoryTheory Opposite HomogeneousLocalization
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K]

abbrev originalCobleCubicSquarePlaneOpen (i : Fin 3) :=
  Proj.basicOpen (planeGrade K) (planeY K i)

abbrev originalCobleCubicSquarePlaneNumerator (p : planeGrade K 3) : planeGrade K 6 :=
  ⟨p.val^2, SetLike.pow_mem_graded 2 p.property⟩

abbrev originalCobleSexticDegreeSixNumerator : planeGrade K 6 :=
  ⟨literalSexticImplicitEquation K,literalSexticImplicitEquation_homogeneous K⟩

def originalCoblePlaneHomogeneousSection (n : ℕ) (p : planeGrade K n) :
    Γ(Proj.twistingSheaf (planeGrade K) (n : ℤ),⊤) :=
  Proj.toTwistingSheaf (planeGrade K) rfl ⊤ p

def originalCoblePlaneHomogeneousChartCoefficient (n : ℕ) (p : planeGrade K n) (i : Fin 3) :
    Γ(Proj (planeGrade K),originalCobleCubicSquarePlaneOpen K i) :=
  Proj.awayToSection (planeGrade K) (planeY K i)
    (Away.mk (planeGrade K) (planeY_grade K i) n p.val
      (by simpa only [Nat.nsmul_eq_mul,Nat.mul_one] using p.property))

abbrev originalCoblePlaneHomogeneousChartGenerator (n : ℕ) (i : Fin 3) :
    Γ(Proj.twistingSheaf (planeGrade K) (n : ℤ),originalCobleCubicSquarePlaneOpen K i) :=
  Proj.twistingSheaf.epiThinChartGenerator (n : ℤ) (planeY K i) (planeY_grade K i)
    (originalCobleCubicSquarePlaneOpen K i) le_rfl

theorem original_coble_plane_native_homogeneous_section_frame (n : ℕ) (p : planeGrade K n) (i : Fin 3) :
    (Proj.twistingSheaf (planeGrade K) (n : ℤ)).presheaf.map
        (originalCobleCubicSquarePlaneOpen K i).leTop.op (originalCoblePlaneHomogeneousSection K n p) =
      originalCoblePlaneHomogeneousChartCoefficient K n p i • originalCoblePlaneHomogeneousChartGenerator K n i := by
  let U := originalCobleCubicSquarePlaneOpen K i
  have hRes : (Proj.twistingSheaf (planeGrade K) (n : ℤ)).presheaf.map U.leTop.op
      (originalCoblePlaneHomogeneousSection K n p) = Proj.toTwistingSheaf (planeGrade K) rfl U p :=
    Proj.res_toTwistingSheaf rfl U.leTop p
  rw [hRes]
  apply Proj.twistingSheaf.ext
  intro x
  let _ := x.val.isPrime
  unfold originalCoblePlaneHomogeneousChartCoefficient originalCoblePlaneHomogeneousChartGenerator
  erw [Proj.twistingSheaf.smul_apply,Proj.toTwistingSheaf_apply_apply,Proj.val_awayToSection_mk_apply,
    Proj.twistingSheaf.epiThinChartGenerator_apply,Localization.mk_mul]
  apply Localization.mk_eq_mk_iff.mpr
  apply Localization.r_of_eq
  simp [mul_comm]

theorem original_coble_native_cubic_square_coefficient (p : planeGrade K 3) (i : Fin 3) :
    originalCoblePlaneHomogeneousChartCoefficient K 6 (originalCobleCubicSquarePlaneNumerator K p) i =
      (originalCoblePlaneHomogeneousChartCoefficient K 3 p i)^2 := by
  apply Subtype.ext
  funext x
  let _ := x.val.isPrime
  apply HomogeneousLocalization.val_injective _
  let W := (⟨planeY K i,x.property⟩ : x.val.asHomogeneousIdeal.toIdeal.primeCompl)
  have hC : ((originalCoblePlaneHomogeneousChartCoefficient K 3 p i).val x).val =
      Localization.mk p.val (W^3) :=
    Proj.val_awayToSection_mk_apply (planeY_grade K i) 3 p.val
      (by simpa only [Nat.nsmul_eq_mul,Nat.mul_one] using p.property) x
  have hQ : ((originalCoblePlaneHomogeneousChartCoefficient K 6
      (originalCobleCubicSquarePlaneNumerator K p) i).val x).val =
      Localization.mk (p.val^2) (W^6) :=
    Proj.val_awayToSection_mk_apply (planeY_grade K i) 6 (p.val^2)
      (by simpa only [Nat.nsmul_eq_mul,Nat.mul_one] using
        (originalCobleCubicSquarePlaneNumerator K p).property) x
  have hPow : (W^3)^2 = W^6 := (pow_mul W 3 2).symm
  have hR := (congrArg HomogeneousLocalization.val
      (Proj.pow_apply (planeGrade K) (originalCoblePlaneHomogeneousChartCoefficient K 3 p i) x 2)).trans
    ((HomogeneousLocalization.val_pow _ _).trans ((congrArg (fun z => z^2) hC).trans
      ((Localization.mk_pow 2 p.val (W^3)).trans (congrArg (Localization.mk (p.val^2)) hPow))))
  exact hQ.trans hR.symm

end EPIPaperISexticProj
