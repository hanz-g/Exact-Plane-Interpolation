import EPIPaperISexticOriginalImplicitEquation
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic

/-! Multiplication by the q-th power of the actual original sextic
equation between the actual Proj twisting modules. This uses the
existing pointwise multiplication, not a restored monoidal tower. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K]

private theorem originalSexticPower_grade (q : ℕ) :
    literalSexticImplicitEquation K ^ q ∈ planeGrade K (6*q) := by
  have h : literalSexticImplicitEquation K ∈ planeGrade K 6 :=
    literalSexticImplicitEquation_homogeneous K
  have hq : literalSexticImplicitEquation K ^ q ∈ planeGrade K (q • (6 : ℕ)) :=
    SetLike.pow_mem_graded q h
  have he : q • (6 : ℕ) = 6*q := (Nat.nsmul_eq_mul q 6).trans (Nat.mul_comm q 6)
  exact he ▸ hq

def originalCoblePlaneSexticPowerSection (q : ℕ) :
    Γ(Proj.twistingSheaf (planeGrade K) ((6*q : ℕ) : ℤ),⊤) :=
  Proj.toTwistingSheaf (planeGrade K) rfl ⊤
    ⟨literalSexticImplicitEquation K ^ q, originalSexticPower_grade K q⟩

/-- The literal numerator of the homogeneous section is the same F^q. -/
theorem originalCoblePlaneSexticPowerSection_value (q : ℕ)
    (x : (⊤ : (Proj (planeGrade K)).Opens)) :
    (originalCoblePlaneSexticPowerSection K q).val x =
      Localization.mk (literalSexticImplicitEquation K ^ q) 1 :=
  Proj.toTwistingSheaf_apply_apply rfl ⊤ _ x

def originalCoblePlaneSexticPowerMul (q : ℕ) (e : ℤ) :
    Proj.twistingSheaf (planeGrade K) e ⟶
      Proj.twistingSheaf (planeGrade K) (e + ((6*q : ℕ) : ℤ)) where
  val.app U := ModuleCat.ofHom
    (X := (Proj.twistingSheaf (planeGrade K) e).val.obj U)
    (Y := (Proj.twistingSheaf (planeGrade K) (e + ((6*q : ℕ) : ℤ))).val.obj U)
    ((Proj.twistingSheaf.mul (planeGrade K) U.unop e ((6*q : ℕ) : ℤ)).flip
      ((Proj.twistingSheaf (planeGrade K) ((6*q : ℕ) : ℤ)).presheaf.map U.unop.leTop.op
        (originalCoblePlaneSexticPowerSection K q)))
  val.naturality _ := rfl

/-- On every actual open and at every actual point, the original
multiplication reads back as multiplying by F^q/1. -/
theorem originalCoblePlaneSexticPowerMul_value (q : ℕ) (e : ℤ)
    (U : (Proj (planeGrade K)).Opens) (s : Γ(Proj.twistingSheaf (planeGrade K) e,U))
    (x : U) :
    ((originalCoblePlaneSexticPowerMul K q e).app U s).val x =
      s.val x * Localization.mk (literalSexticImplicitEquation K ^ q) 1 := by
  have h : ((originalCoblePlaneSexticPowerMul K q e).app U s).val x =
      s.val x * (originalCoblePlaneSexticPowerSection K q).val
        ⟨x.val, U.leTop.le x.property⟩ := rfl
  exact h.trans (congrArg (fun z => s.val x * z)
    (originalCoblePlaneSexticPowerSection_value K q ⟨x.val, U.leTop.le x.property⟩))

end EPIPaperISexticProj
