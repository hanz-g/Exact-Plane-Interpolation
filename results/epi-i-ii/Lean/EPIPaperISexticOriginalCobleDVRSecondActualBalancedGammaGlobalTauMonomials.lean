import EPIPaperISexticOriginalCobleDVRSecondActualBalancedGammaGlobalTauMonomialSection
/-! The original selected actual Gamma global section theorem is in the preceding module.
Compare its actual unit section with the explicitly chosen biproduct morphism in the same
Scheme.Modules category. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev G := OriginalCobleActualStrictTransform K
private abbrev c := originalCobleDVRSecondCenterInclusion K (v K)
private abbrev I := originalCobleDVRSecondCenter K (v K)
private abbrev M : (G K).Modules := (Scheme.Modules.pullback (c K)).obj (I K).sheaf
private abbrev O : (G K).Modules := SheafOfModules.unit (G K).ringCatSheaf
private abbrev L := originalCobleActualBalancedGammaNamedLine K 2
private abbrev A₀ := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev Q (A : A₀ K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A
private abbrev P (A : A₀ K) (r : Q K A) := OriginalCobleDVRActualGammaAReciprocalEulerOrderedData K A r
variable (A : A₀ K) (r : Q K A) (s : P K A r)
private abbrev f (i : Fin 2) := originalCobleDVRSecondActualBalancedGammaConormalSummandMap K A r s i
private abbrev τ := originalCobleDVRSecondConormalGlobalTauArrow K (v K)
private abbrev a (i : Fin 2) := originalCobleActualBalancedGammaNamedMonomialSection K 2 i
private abbrev w : Γ(M K,⊤) := (f K A r s 1).app ⊤ (a K 1)-(f K A r s 0).app ⊤ (a K 0)

def originalCobleDVRSecondActualBalancedGammaMonomialTauLift : O K⟶(L K⊞L K) :=
  biprod.lift ((L K).unitHomEquivTop.symm (-(a K 0))) ((L K).unitHomEquivTop.symm (a K 1))

theorem original_Coble_DVR_second_actual_balanced_Gamma_global_tau_is_monomial_pair :
    τ K=originalCobleDVRSecondActualBalancedGammaMonomialTauLift K≫
      (originalCobleDVRSecondActualBalancedGammaConormalIso K A r s).hom := by
  let x : O K⟶L K := (L K).unitHomEquivTop.symm (-(a K 0))
  let z : O K⟶L K := (L K).unitHomEquivTop.symm (a K 1)
  have hx : (L K).unitHomEquivTop x = -(a K 0) :=
    Equiv.apply_symm_apply (L K).unitHomEquivTop _
  have hz : (L K).unitHomEquivTop z = a K 1 :=
    Equiv.apply_symm_apply (L K).unitHomEquivTop _
  have hAdd (g₀ g₁ : O K⟶M K) :
      (M K).unitHomEquivTop (g₀ + g₁) =
        (M K).unitHomEquivTop g₀ + (M K).unitHomEquivTop g₁ := by
    let one : Γ(O K,⊤) := (1 : Γ(G K,⊤))
    change (g₀ + g₁).app ⊤ one = g₀.app ⊤ one + g₁.app ⊤ one
    rw [Hom.add_app,AddCommGrpCat.hom_add_apply]
  have hCompose : (originalCobleDVRSecondActualBalancedGammaMonomialTauLift K≫
      (originalCobleDVRSecondActualBalancedGammaConormalIso K A r s).hom) =
      x≫f K A r s 0 + z≫f K A r s 1 := by
    rw [original_Coble_DVR_second_actual_balanced_Gamma_conormal_iso_hom]
    exact biprod.lift_desc (C := (G K).Modules) (f := x) (g := z)
      (h := f K A r s 0) (i := f K A r s 1)
  have h₀ : (M K).unitHomEquivTop (x≫f K A r s 0) =
      -((f K A r s 0).app ⊤ (a K 0)) :=
    (unitHomEquivTop_comp (L K) x (f K A r s 0)).trans
      ((congrArg ((f K A r s 0).app ⊤).hom hx).trans
        (map_neg ((f K A r s 0).app ⊤).hom (a K 0)))
  have h₁ : (M K).unitHomEquivTop (z≫f K A r s 1) =
      (f K A r s 1).app ⊤ (a K 1) :=
    (unitHomEquivTop_comp (L K) z (f K A r s 1)).trans
      (congrArg ((f K A r s 1).app ⊤).hom hz)
  apply (M K).unitHomEquivTop.injective
  calc
    (M K).unitHomEquivTop (τ K) = w K A r s :=
      original_Coble_DVR_second_actual_balanced_Gamma_global_tau_monomial_section K A r s
    _ = -((f K A r s 0).app ⊤ (a K 0)) + (f K A r s 1).app ⊤ (a K 1) := by
      unfold w
      rw [sub_eq_add_neg,add_comm]
    _ = (M K).unitHomEquivTop (x≫f K A r s 0) +
        (M K).unitHomEquivTop (z≫f K A r s 1) :=
      congrArg₂ (· + ·) h₀.symm h₁.symm
    _ = (M K).unitHomEquivTop (x≫f K A r s 0 + z≫f K A r s 1) :=
      (hAdd _ _).symm
    _ = (M K).unitHomEquivTop
        (originalCobleDVRSecondActualBalancedGammaMonomialTauLift K≫
          (originalCobleDVRSecondActualBalancedGammaConormalIso K A r s).hom) :=
      congrArg (fun g : O K⟶M K => (M K).unitHomEquivTop g) hCompose.symm

end EPIPaperISexticProj.E0AlgebraicSpecialization
