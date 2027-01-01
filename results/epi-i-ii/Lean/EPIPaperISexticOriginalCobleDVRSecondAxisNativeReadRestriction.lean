import EPIPaperISexticOriginalCobleDVRSecondCentreAffineRestriction
import EPIPaperISexticOriginalCobleDVRSecondAxisNativeCoefficients

/-! All the native Γ coefficient reads (scale, moment numerator,
denominator, y and x) commute with the restriction to the same actual
smaller first-family affine. This gives one ring for mixed Euler
comparisons, preserving the original branch/coefficient morphism. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev S := Proj (grade K)
private abbrev D (U : (Y K v).affineOpens) := OriginalCobleDVRSecondCentreAffineRing K v U
private abbrev f (U : (Y K v).affineOpens) := originalCobleDVRSecondAxisNativeToBinary K v U

theorem originalCobleDVRSecondAxisNativeRead_smaller_actual_affine
    {U W : (Y K v).affineOpens} (h : W≤U)
    (V : (S K).Opens) (hU : ⊤ ≤ (f K v U) ⁻¹ᵁ V) (hW : ⊤ ≤ (f K v W) ⁻¹ᵁ V)
    (a : Γ(S K,V)) :
    originalCobleDVRSecondCentreAffineRestriction K v h
      (originalCobleDVRSecondAxisNativeRead K v U V hU a) =
      originalCobleDVRSecondAxisNativeRead K v W V hW a := by
  let A := CommRingCat.of (D K v U)
  let B := CommRingCat.of (D K v W)
  let r := CommRingCat.ofHom (originalCobleDVRSecondCentreAffineRestriction K v h)
  let β := Spec.map r
  let e := β.preimage_top.ge
  have hg : β ≫ f K v U = f K v W :=
    (Category.assoc _ _ _).symm.trans
      (congrArg (fun z => z ≫ (originalCobleStrictTransformIsoSource K).hom)
        (originalCobleDVRSecondCentreAffineRestriction_over_Gamma K v h))
  have ht : (⊤ : (Spec B).Opens) ≤ (β ≫ f K v U) ⁻¹ᵁ V := by
    rw [Scheme.Hom.comp_preimage]
    exact e.trans (β.preimage_mono hU)
  have hb : β.appLE (⊤ : (Spec A).Opens) ⊤ e = β.appTop := β.appLE_eq_app
  have hcomp : (f K v U).appLE V ⊤ hU ≫ β.appTop = (f K v W).appLE V ⊤ hW :=
    (congrArg (fun z => (f K v U).appLE V ⊤ hU ≫ z) hb.symm).trans
      ((Scheme.Hom.appLE_comp_appLE β (f K v U) V ⊤ ⊤ hU e).trans
        (Scheme.Hom.congr_appLE _ hg V ⊤ ht hW))
  let x := (f K v U).appLE V ⊤ hU a
  change r ((Scheme.ΓSpecIso A).hom x) =
    (Scheme.ΓSpecIso B).hom ((f K v W).appLE V ⊤ hW a)
  exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality r) x).symm.trans
    (congrArg (Scheme.ΓSpecIso B).hom (ConcreteCategory.congr_hom hcomp a))

end EPIPaperISexticProj.E0AlgebraicSpecialization
