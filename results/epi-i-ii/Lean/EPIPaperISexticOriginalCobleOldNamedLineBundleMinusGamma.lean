import EPIActualNativeNamedDualTensorIso
import EPIPaperISexticOriginalCobleOldLinearHomModuleH0Zero

/-! Genuine H⁰ vanishing for the named original Coble line expression.
The factor for the positive exceptional divisor is the actual
structure-module dual of the negative exceptional ideal power. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev Y := OriginalCobleGluedOldArm K
private abbrev A (t : ℕ) : (Y K).Modules := ((originalCobleOldExceptionalIdeal K)^t).sheaf
private abbrev O : (Y K).Modules := SheafOfModules.unit (Y K).ringCatSheaf
private abbrev L (d : ℤ) : (Y K).Modules :=
  (pullback (originalCobleGluedOldProjection K)).obj (Proj.twistingSheaf (planeGrade K) d)
private abbrev T (d : ℤ) : (Y K).Modules :=
  TauCeti.SheafOfModules.tensorProduct (Y K).sheaf (originalCobleStrictTransformIdeal K).sheaf (L K d)

/-- The actual site-module dual of the negative exceptional power. -/
def originalCobleOld_positiveExceptionalPower (t : ℕ) : (Y K).Modules :=
  nativeLinearHomModuleSheaf (A K t) (O K)

/-- The named old line expression, with the factors written in the
order of the already checked canonical evaluation. -/
def originalCobleOld_lineBundleMinusStrictTransform (d : ℤ) (t : ℕ) : (Y K).Modules :=
  TauCeti.SheafOfModules.tensorProduct (Y K).sheaf
    (T K d) (originalCobleOld_positiveExceptionalPower K t)

/-- This is the canonical site tensor-to-Hom isomorphism for the same
strict transform ideal, source curve and old projection. -/
def originalCobleOld_lineBundleMinusStrictTransformIso (d : ℤ) (t : ℕ) :
    originalCobleOld_lineBundleMinusStrictTransform K d t ≅
      nativeLinearHomModuleSheaf (A K t) (T K d) := by
  refine nativeNamedDualTensorIso (A K t) (T K d) ?_
  intro U x hx
  obtain ⟨V,hVU,hxV,hV⟩ := originalCobleOld_exceptionalPower_cofinal_frames K U x hx
  exact ⟨V,hVU,hxV,hV t⟩

/-- The original named (L_X(-\Gamma)) tensor expression has no
nonzero global module section when (0\le d<6). -/
theorem originalCobleOld_lineBundleMinusStrictTransform_H0_eq_zero
    (d : ℕ) (hd : d < 6) (t : ℕ)
    (s : Γ(originalCobleOld_lineBundleMinusStrictTransform K (d : ℤ) t,⊤)) : s = 0 := by
  let e := originalCobleOld_lineBundleMinusStrictTransformIso K (d : ℤ) t
  let f := Scheme.Modules.Hom.app (X := Y K) e.hom ⊤
  let _ : IsIso f :=
    (Scheme.Modules.Hom.isIso_iff_isIso_app (φ := e.hom)).1 (CategoryTheory.Iso.isIso_hom e) ⊤
  have hz : f s = 0 := originalCobleOld_namedTensor_linearHom_module_H0_eq_zero K d hd t (f s)
  exact (ConcreteCategory.bijective_of_isIso f).injective (hz.trans f.hom.map_zero.symm)

end EPIPaperISexticProj.E0AlgebraicSpecialization
