import EPIPaperISexticOriginalCobleDVRSecondExtendingSourceOldIso
import EPIPaperISexticOriginalCobleDVRSecondExtendingTargetOldProducts

/-! The actual native source and the ambient target before the W twist
on the actual W are pulled back from the same original Gamma. This
does not identify the actual exceptional module power with its zero
image on W. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualNativeRegularProductPullback
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev F := originalCobleDVRFirstGlued K v
private abbrev i := originalCobleDVRSecondCentralToGlobal K v
private abbrev w := originalCobleDVRSecondGlobalWToCentral K v
private abbrev p := originalCobleDVRSecondGlobalProjection K v
private abbrev G := originalCobleDVRSecondGlobalWToGamma K v
private abbrev j := originalCobleDVROldToFirst K v
private abbrev a := (originalCobleStrictTransformIdeal K).subschemeι
private abbrev J₀ := originalCobleOldExceptionalIdeal K

theorem originalCobleDVRSecond_W_to_first_via_old_Gamma :
    ((w K v ≫ i K v) ≫ p K v) = (G K v ≫ a K) ≫ j K v := by
  let r := originalCobleDVRSecondCentralToOld K v
  exact (Category.assoc (w K v) (i K v) (p K v)).trans
    ((congrArg (fun b => w K v ≫ b) (originalCobleDVRSecondCentralOverOld_cartesian K v).w).trans
      ((Category.assoc (w K v) r (j K v)).symm.trans
        (congrArg (fun b => b ≫ j K v)
          (originalCobleDVRSecondGlobalWToCentral_over_Gamma_cartesian K v).w)))

/-- Genuine native pullback of any first-family module, using the
literal original W→Gamma→Old→first-family factorisation. -/
def originalCobleDVRSecond_W_pullback_from_old_Gamma (M : (F K v).Modules) :
    (pullback (w K v)).obj ((pullback (i K v)).obj ((pullback (p K v)).obj M)) ≅
      (pullback (G K v)).obj ((pullback (a K)).obj ((pullback (j K v)).obj M)) := by
  let e₁ := (pullbackComp (w K v) (i K v)).app ((pullback (p K v)).obj M)
  let e₂ := ((pullbackComp (w K v ≫ i K v) (p K v)) ≪≫
    pullbackCongr (originalCobleDVRSecond_W_to_first_via_old_Gamma K v)).app M
  let e₃ := ((pullbackComp (G K v ≫ a K) (j K v)).app M).symm
  let e₄ := ((pullbackComp (G K v) (a K)).app ((pullback (j K v)).obj M)).symm
  exact e₁ ≪≫ e₂ ≪≫ e₃ ≪≫ e₄

theorem originalCobleDVRSecond_W_source_from_old_Gamma (t : ℕ) :
    Nonempty ((pullback (w K v)).obj ((pullback (i K v)).obj
        (originalCobleDVRSecondExtendingSource K v t)) ≅
      (pullback (G K v)).obj ((pullback (a K)).obj ((J₀ K)^t).sheaf)) := by
  let J := originalCobleDVRFirstMarkedExceptionalIdeal K v
  obtain ⟨e,_⟩ := originalCobleDVRFirst_actual_old_J_power_module_comparison K v t
  exact ⟨originalCobleDVRSecond_W_pullback_from_old_Gamma K v ((J^t).sheaf) ≪≫
    (pullback (G K v)).mapIso ((pullback (a K)).mapIso e)⟩

theorem originalCobleDVRSecond_W_ambient_from_old_Gamma (d q : ℕ) :
    Nonempty ((pullback (w K v)).obj ((pullback (i K v)).obj
        (originalCobleDVRSecondExtendingAmbient K v d q)) ≅
      (pullback (G K v)).obj ((pullback (a K)).obj
        (product ((J₀ K)^(2*q)) (originalCobleOldActualPulledTwist K d)))) := by
  obtain ⟨e,_⟩ := originalCobleDVRFirstMarkedPlaneTwist_old_actual_product_iso K v d (2*q)
  exact ⟨originalCobleDVRSecond_W_pullback_from_old_Gamma K v
    (originalCobleDVRFirstMarkedPlaneTwist K v d (2*q)) ≪≫
      (pullback (G K v)).mapIso ((pullback (a K)).mapIso e)⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
