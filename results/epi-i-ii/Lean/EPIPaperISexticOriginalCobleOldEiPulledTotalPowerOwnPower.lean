import EPIPaperISexticOriginalCobleWholeOldEiTotalOwnIdeal
import EPIPaperISexticOriginalCobleOldGammaTwiceExceptionalPunctureIdeal
import EPIActualNativePulledIdealInclusionIso
import EPIActualNativeRegularIdealPullbackAtlases

/-! On the actual labelled whole old E_i, the canonical inclusion
J^t → I(E_i)^t induces an isomorphism of native pulled modules.
This does not assert that their image ideals along the closed arrow
are nonzero, and does not replace the exceptional curve. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TopologicalSpace Opposite Scheme.Modules Scheme.IdealSheafData
open EPI.ActualNativePulledIdealInclusionIso EPI.ActualNativeRegularIdealPullback
open EPI.ActualRegularPrincipalPullback
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev Y := OriginalCobleGluedOldArm K
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev p (i : Fin 10) := pullback.fst (originalCobleGluedOldProjection K)
  (originalCobleGluedOldMarkedPlaneFieldPoint K (originalCobleFinTenOrder i))
private abbrev J := originalCobleOldExceptionalIdeal K
private abbrev D (i : Fin 10) := originalCobleOldIndividualExceptionalIdeal K i

theorem originalCobleOld_total_exceptional_power_le_individual (i : Fin 10) (t : ℕ) :
    (J K)^t ≤ (D K i)^t :=
  pow_le_pow_left (original_coble_old_J_le_actual_individual_exceptional_ideal K i) t

theorem originalCobleOld_Ei_common_regular_power_generator (i : Fin 10) (t : ℕ) (x : E K i) :
    ∃ V : (Y K).affineOpens, p K i x ∈ V.val ∧
      ∃ a : Γ(Y K,V.val), IsSMulRegular Γ(Y K,V.val) a ∧
        ((J K)^t).ideal V = Ideal.span (Set.singleton a) ∧
        ((D K i)^t).ideal V = Ideal.span (Set.singleton a) := by
  obtain ⟨U,hU,hEq⟩ := original_coble_whole_old_Ei_total_exceptional_equals_own_on_neighbourhood K i x
  obtain ⟨W,hW,a,ha⟩ := originalCobleOldExceptionalPowers_regular_principal_on_ambient K (p K i x)
  have hx : p K i x ∈ U.val ⊓ W.val := ⟨hU,hW⟩
  obtain ⟨V,hVa,hV,hVUW⟩ := exists_isAffineOpen_mem_and_subset hx
  let B : (Y K).affineOpens := ⟨V,hVa⟩
  have hBU : B.val ≤ U.val := hVUW.trans inf_le_left
  have hBW : B.val ≤ W.val := hVUW.trans inf_le_right
  let r := (Y K).presheaf.map (homOfLE hBW).op
  let s := (Y K).presheaf.map (homOfLE hBU).op
  let b := r (a^t)
  have hJ : ((J K)^t).ideal B = Ideal.span (Set.singleton b) :=
    (((J K)^t).map_ideal hBW).symm.trans
      ((congrArg (Ideal.map r.hom) (ha t).2).trans
        ((Ideal.map_span r.hom _).trans
          (congrArg Ideal.span (Set.image_singleton (f := r.hom) (a := a^t)))))
  obtain ⟨c,hc,hcI⟩ := regularPrincipal_affine_shrink ((J K)^t) W B hBW (a^t) (ha t).1 (ha t).2
  have hb : IsRegular b := regular_of_regular_mem_principal hc (hJ ▸ hcI)
  have hPower : ((J K)^t).ideal U = ((D K i)^t).ideal U := by
    change ((J K).ideal U)^t = ((D K i).ideal U)^t
    exact congrArg (fun J : Ideal Γ(Y K,U.val) => J^t) hEq
  have hEqB : ((J K)^t).ideal B = ((D K i)^t).ideal B :=
    (((J K)^t).map_ideal hBU).symm.trans
      ((congrArg (Ideal.map s.hom) hPower).trans (((D K i)^t).map_ideal hBU))
  exact ⟨B,hV,b,hb.left,hJ,hEqB.symm.trans hJ⟩

theorem originalCobleOld_Ei_pulled_total_power_to_own_power_isIso (i : Fin 10) (t : ℕ) :
    IsIso ((Scheme.Modules.pullback (p K i)).map (((J K)^t).sheafHomOfLE
      (originalCobleOld_total_exceptional_power_le_individual K i t))) :=
  actual_native_pulled_ideal_inclusion_isIso_of_same_regular_generator_at_image
    (p K i) ((J K)^t) ((D K i)^t)
    (originalCobleOld_total_exceptional_power_le_individual K i t)
    (originalCobleOld_Ei_common_regular_power_generator K i t)

end EPIPaperISexticProj.E0AlgebraicSpecialization
