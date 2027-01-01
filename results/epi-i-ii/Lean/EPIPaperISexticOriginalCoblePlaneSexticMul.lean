import EPIPaperISexticOriginalImplicitEquation
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic

/-! The actual defining sextic multiplies the actual twisting sheaves.
This is a native O-linear sheaf map with its pointwise readback; the
identification of its image with the ideal times the twist is separate. -/
noncomputable section
namespace EPIPaperISexticProj
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]

private def originalCobleSexticHomogeneous₆ : planeGrade K 6 :=
  ⟨literalSexticImplicitEquation K, literalSexticImplicitEquation_homogeneous K⟩

def originalCoblePlaneSexticSection (U : (Proj (planeGrade K)).Opens) :
    Γ(Proj.twistingSheaf (planeGrade K) 6, U) :=
  Proj.toTwistingSheaf (planeGrade K) (j := 6) rfl U (originalCobleSexticHomogeneous₆ K)

def originalCoblePlaneSexticMulLin (n : ℤ) (U : (Proj (planeGrade K)).Opens) :
    Γ(Proj.twistingSheaf (planeGrade K) n, U) →ₗ[Γ(Proj (planeGrade K), U)]
      Γ(Proj.twistingSheaf (planeGrade K) (6+n), U) :=
  Proj.twistingSheaf.mul (planeGrade K) U 6 n (originalCoblePlaneSexticSection K U)

private def originalCoblePlaneSexticMulPresheaf (n : ℤ) :
    (Proj.twistingSheaf (planeGrade K) n).presheaf ⟶
      (Proj.twistingSheaf (planeGrade K) (6+n)).presheaf where
  app V := AddCommGrpCat.ofHom (originalCoblePlaneSexticMulLin K n V.unop).toAddMonoidHom
  naturality V W h := by
    apply ConcreteCategory.hom_ext _ _
    intro s
    change originalCoblePlaneSexticMulLin K n W.unop
        ((Proj.twistingSheaf (planeGrade K) n).presheaf.map h s) =
      (Proj.twistingSheaf (planeGrade K) (6+n)).presheaf.map h
        (originalCoblePlaneSexticMulLin K n V.unop s)
    let a := originalCoblePlaneSexticSection K V.unop
    have hs : (Proj.twistingSheaf (planeGrade K) 6).presheaf.map h a =
        originalCoblePlaneSexticSection K W.unop :=
      Proj.res_toTwistingSheaf (n := (6 : ℤ)) (j := 6) rfl h.unop
        (originalCobleSexticHomogeneous₆ K)
    have hm := Proj.twistingSheaf.res_mul h.unop a s
    exact ((hm.trans
      (congrArg (fun t => Proj.twistingSheaf.mul (planeGrade K) W.unop 6 n t
        ((Proj.twistingSheaf (planeGrade K) n).presheaf.map h s)) hs))).symm

/-- Multiplication by the globally defined original degree-six equation. -/
def originalCoblePlaneSexticMul (n : ℤ) :
    Proj.twistingSheaf (planeGrade K) n ⟶ Proj.twistingSheaf (planeGrade K) (6+n) :=
  (SheafOfModules.fullyFaithfulForget _).preimage <|
    PresheafOfModules.homMk (originalCoblePlaneSexticMulPresheaf K n)
      fun U r s => (originalCoblePlaneSexticMulLin K n U.unop).map_smul r s

theorem originalCoblePlaneSexticMul_app (n : ℤ) (U : (Proj (planeGrade K)).Opens)
    (s : Γ(Proj.twistingSheaf (planeGrade K) n, U)) (x : U) :
    ((originalCoblePlaneSexticMul K n).app U s).val x =
      Localization.mk (literalSexticImplicitEquation K) 1 * s.val x := by
  change (originalCoblePlaneSexticMulLin K n U s).val x = _
  exact (Proj.twistingSheaf.mul_apply (originalCoblePlaneSexticSection K U) s x).trans
    (congrArg (fun z => z * s.val x)
      (Proj.toTwistingSheaf_apply_apply (n := (6 : ℤ)) (j := 6) rfl U
        (originalCobleSexticHomogeneous₆ K) x))

theorem originalCoblePlaneSexticMul_app_injective (n : ℤ) (U : (Proj (planeGrade K)).Opens) :
    Function.Injective ((originalCoblePlaneSexticMul K n).app U) := by
  intro s t h
  apply Proj.twistingSheaf.ext
  intro x
  let p : Ideal (SexticPlanePoly K) := x.val.asHomogeneousIdeal.toIdeal
  let _ : p.IsPrime := x.val.isPrime
  let R := Localization.AtPrime p
  let _ : IsDomain R := inferInstanceAs (IsDomain (Localization.AtPrime p))
  let z : R := Localization.mk (literalSexticImplicitEquation K) 1
  have hnon : z ≠ 0 := by
    change (Localization.mk (literalSexticImplicitEquation K) (1 : p.primeCompl) : R) ≠ 0
    rw [Localization.mk_one_eq_algebraMap]
    intro hz
    exact literalSexticImplicitEquation_ne_zero K
      ((IsLocalization.injective R p.primeCompl_le_nonZeroDivisors)
        (hz.trans (map_zero (algebraMap (SexticPlanePoly K) R)).symm))
  have hx : z * s.val x = z * t.val x :=
    (originalCoblePlaneSexticMul_app K n U s x).symm.trans
      ((congrArg (fun a => a.val x) h).trans (originalCoblePlaneSexticMul_app K n U t x))
  exact mul_left_cancel₀ hnon hx

end EPIPaperISexticProj
