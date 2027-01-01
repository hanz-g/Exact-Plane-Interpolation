import EPIPaperISexticOriginalCobleDVRSecondNativeExtendingModules
import EPIPaperISexticOriginalCobleDVRSecondWIdealOnOld
import EPIPaperISexticOriginalCobleOldActualCartierProduct

/-! On the exact old section of the original central fibre, identify
the composed scheme arrow and the two original powers of the ideal
sheaves. The pullback functors are composed, not replaced by image
modules in these statements. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.IdealSheafData
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
variable (x : OriginalCobleGluedOldArm K ⟶ OriginalCobleDVRSecondCentralFibre K v)
variable (hx : x ≫ originalCobleDVRSecondCentralToOld K v = 𝟙 (OriginalCobleGluedOldArm K))

private abbrev z := originalCobleDVRSecondCentralToGlobal K v
private abbrev p := originalCobleDVRSecondGlobalProjection K v
private abbrev r := originalCobleDVRSecondCentralToOld K v
private abbrev j := originalCobleDVROldToFirst K v
private abbrev J := originalCobleDVRFirstMarkedExceptionalIdeal K v
private abbrev W := (originalCobleDVRSecondGlobalExceptionalInclusion K v).ker
private abbrev J₀ := originalCobleOldExceptionalIdeal K
private abbrev D := originalCobleStrictTransformIdeal K

include hx in
theorem actual_old_section_second_projection :
    (x ≫ z K v) ≫ p K v = j K v := by
  exact (Category.assoc x (z K v) (p K v)).trans
    ((congrArg (fun a => x ≫ a) (originalCobleDVRSecondCentralOverOld_cartesian K v).w).trans
      ((Category.assoc x (r K v) (j K v)).symm.trans
        ((congrArg (fun a => a ≫ j K v) hx).trans (Category.id_comp (j K v)))))

include hx in
/-- The underlying native pullback source, before comparison with the
image ideal module, is the first exceptional ideal power pulled back by
the actual old first-fibre map. -/
def originalCobleDVRSecondExtendingSource_old_pullbackComp (t : ℕ) :
    (Scheme.Modules.pullback (x ≫ z K v)).obj (originalCobleDVRSecondExtendingSource K v t) ≅
      (Scheme.Modules.pullback (j K v)).obj ((J K v)^t).sheaf :=
  ((pullbackComp (x ≫ z K v) (p K v)) ≪≫
    pullbackCongr (actual_old_section_second_projection K v x hx)).app ((J K v)^t).sheaf

include hx in
/-- The same equality of actual pullbacks before the W ideal multiple
identifies the original ambient side without assuming a closed tensor rule. -/
def originalCobleDVRSecondExtendingAmbient_old_pullbackComp (d q : ℕ) :
    (Scheme.Modules.pullback (x ≫ z K v)).obj (originalCobleDVRSecondExtendingAmbient K v d q) ≅
      (Scheme.Modules.pullback (j K v)).obj (originalCobleDVRFirstMarkedPlaneTwist K v d (2*q)) :=
  ((pullbackComp (x ≫ z K v) (p K v)) ≪≫
    pullbackCongr (actual_old_section_second_projection K v x hx)).app
      (originalCobleDVRFirstMarkedPlaneTwist K v d (2*q))

include hx in
/-- The product of the actual restricted powers is exactly the qth
power of the original total sextic ideal. This does not replace either
pulled module by its image. -/
theorem originalCobleDVRSecondExtendingOld_actual_product_ideals (q : ℕ) :
    (((J K v)^(2*q)).comap (j K v)) *
        (((W K v)^q).comap (x ≫ z K v)) =
      ((literalSexticOriginalQuotientToPlane K).ker.comap (originalCobleGluedOldProjection K))^q := by
  rw [comap_pow,comap_pow,originalCobleDVRFirstMarkedExceptionalIdeal_specializes,
    originalCobleDVRSecondGlobalW_ambient_ideal_cuts_to_old_Gamma K v x hx,
    originalCobleOld_total_sextic_eq_exceptional_sq_strict,mul_pow,pow_mul]

end EPIPaperISexticProj.E0AlgebraicSpecialization
