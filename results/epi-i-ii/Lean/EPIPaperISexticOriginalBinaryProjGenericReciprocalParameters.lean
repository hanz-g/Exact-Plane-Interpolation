import EPIPaperISexticOriginalBinaryProjRatFuncChart
import EPIPaperISexticOriginalSourceGlobalXZ
import Mathlib.Tactic.Ring

/-! The two original affine parameters are reciprocal in the actual
generic stalk of the original binary Proj. We use the genuine overlap
and its original maps to both degree-one charts. -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite HomogeneousLocalization
open scoped AlgebraicGeometry Polynomial

namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]

private abbrev P := Proj (grade K)
private abbrev x : Poly K := MvPolynomial.X (0 : Fin 2)
private abbrev z : Poly K := MvPolynomial.X (1 : Fin 2)
private abbrev W := Proj.basicOpen (grade K) (x K * z K)

private theorem originalBinaryProjXZ_degree (i : Fin 2) :
    MvPolynomial.X i ∈ grade K 1 :=
  (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X K i)

set_option backward.isDefEq.respectTransparency false in
private theorem originalBinaryProjXZ_product_coord :
    originalSourceXZRingFromX K (literalOriginalSourceXIso K Polynomial.X) *
      originalSourceXZRingFromZ K (zIso K Polynomial.X) = 1 := by
  have hZ : zIso K (Polynomial.X : K[X]) = zCoord K := Polynomial.aeval_X (zCoord K)
  rw [literalOriginalSourceXIso_X, literalOriginalSourceXCoord, hZ, zCoord]
  apply HomogeneousLocalization.val_injective
  simp only [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_one,
    originalSourceXZRingFromX, originalSourceXZRingFromZ,
    EPIPaperISexticChartNorm.awayXRatio_def, HomogeneousLocalization.awayMap_mk, Away.val_mk,
    pow_one, Localization.mk_mul]
  rw [← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, mul_one]
  ring

def originalBinaryProjGenericParameter (i : Fin 2) : (P K).functionField :=
  originalBinaryProjRatFuncEquiv K i (algebraMap K[X] (RatFunc K) Polynomial.X)

set_option backward.isDefEq.respectTransparency false in
theorem originalBinaryProjGenericParameters_mul :
    originalBinaryProjGenericParameter K 0 * originalBinaryProjGenericParameter K 1 = 1 := by
  let X := P K
  let U := originalBinaryProjParameterOpen K 0
  let V := originalBinaryProjParameterOpen K 1
  let η := genericPoint X
  let hw : W K = U ⊓ V := Proj.basicOpen_mul (grade K) (x K) (z K)
  let hU : W K ≤ U := hw.le.trans inf_le_left
  let hV : W K ≤ V := hw.le.trans inf_le_right
  let hη : η ∈ W K :=
    (congrArg (fun S : X.Opens => η ∈ S) hw).mpr
      ⟨originalBinaryProjParameter_hasGeneric K 0, originalBinaryProjParameter_hasGeneric K 1⟩
  let r := Proj.awayToSection (grade K) (x K * z K)
  let w := X.presheaf.germ (W K) η hη
  let f₀ := CommRingCat.ofHom (originalSourceXZRingFromX K)
  let f₁ := CommRingCat.ofHom (originalSourceXZRingFromZ K)
  let a₀ := literalOriginalSourceXIso K (Polynomial.X : K[X])
  let a₁ := zIso K (Polynomial.X : K[X])
  let s₀ := Proj.awayToSection (grade K) (x K)
  let s₁ := Proj.awayToSection (grade K) (z K)
  have he₀ : f₀ ≫ r = s₀ ≫ X.presheaf.map (homOfLE hU).op :=
    Proj.awayMap_awayToSection (grade K) (originalBinaryProjXZ_degree K 1)
      (rfl : x K * z K = x K * z K)
  have he₁ : f₁ ≫ r = s₁ ≫ X.presheaf.map (homOfLE hV).op :=
    Proj.awayMap_awayToSection (grade K) (originalBinaryProjXZ_degree K 0) (mul_comm (x K) (z K))
  have h₀ : w (r (f₀ a₀)) = originalBinaryProjGenericParameter K 0 := by
    have hr := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he₀) a₀
    calc
      _ = w (X.presheaf.map (homOfLE hU).op (s₀ a₀)) := congrArg (fun p => w p) hr
      _ = X.presheaf.germ U η (hU hη) (s₀ a₀) :=
        TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE hU) η hη (s₀ a₀)
      _ = _ := (originalBinaryProjRatFuncEquiv_polynomial K 0 Polynomial.X).symm
  have h₁ : w (r (f₁ a₁)) = originalBinaryProjGenericParameter K 1 := by
    have hr := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he₁) a₁
    calc
      _ = w (X.presheaf.map (homOfLE hV).op (s₁ a₁)) := congrArg (fun p => w p) hr
      _ = X.presheaf.germ V η (hV hη) (s₁ a₁) :=
        TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE hV) η hη (s₁ a₁)
      _ = _ := (originalBinaryProjRatFuncEquiv_polynomial K 1 Polynomial.X).symm
  let φ := w.hom.comp r.hom
  change originalBinaryProjGenericParameter K 0 * originalBinaryProjGenericParameter K 1 = _
  exact (congrArg₂ (· * ·) h₀.symm h₁.symm).trans
    ((map_mul φ _ _).symm.trans ((congrArg φ (originalBinaryProjXZ_product_coord K)).trans (map_one φ)))

end EPIPaperISexticProj
