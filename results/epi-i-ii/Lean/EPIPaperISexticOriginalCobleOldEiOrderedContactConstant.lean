import EPIPaperISexticOriginalCobleWholeOldExceptionalExactGammaPairScalar
import EPIPaperISexticOriginalCobleGammaAOrderedContact

/-! All global regular functions on the original whole E_i have
the same residue at the two literal normalized A-branch maps.
Use their actual field-valued pullback point morphisms, not the
potentially separately ordered Spec(K×K) intersection factors. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev idx (i : Fin 10) := originalCobleFinTenOrder i
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (idx i)
private abbrev π := originalCobleGluedOldProjection K
private abbrev m (i : Fin 10) := originalCobleGluedOldMarkedPlaneFieldPoint K (idx i)
private abbrev toK (i : Fin 10) : E K i ⟶ Spec (CommRingCat.of K) := pullback.snd (π K) (m K i)
private abbrev p (i : Fin 10) (b : Bool) := originalCobleGammaAOrderedContactToExceptional K (b,idx i)

theorem original_coble_actual_Ei_global_scalar_equal_at_ordered_A_contacts
    (i : Fin 10) (s : Γ(E K i,⊤)) :
    (originalOldFibreSpecCoefficient (p K i false)).hom s =
      (originalOldFibreSpecCoefficient (p K i true)).hom s := by
  obtain ⟨C⟩ := originalActualOldMarkedFibrePolynomialCover K i
  let e := originalCobleOldExceptionalLeftFibreIso K i
  let v : Γ(OldMarkedFibre₁ K i,⊤) := e.hom.appTop s
  let l := fun b : Bool => p K i b ≫ e.inv
  have hp (b : Bool) : p K i b ≫ toK K i = 𝟙 _ := by
    change originalCobleGammaAOrderedContactToExceptional K (b,idx i) ≫
      pullback.snd (π K) (m K i) = 𝟙 _
    exact pullback.lift_snd _ _ _
  have he : e.inv ≫ OldMarkedFibre₁_toK K i = toK K i := by
    apply (cancel_epi e.hom).mp
    rw [e.hom_inv_id_assoc]
    exact (originalCobleOldExceptionalLeftFibreIso_over_both K i).2.symm
  have hk (b : Bool) : l b ≫ OldMarkedFibre₁_toK K i = 𝟙 _ :=
    (Category.assoc _ _ _).trans ((congrArg (fun z => p K i b ≫ z) he).trans (hp b))
  have hl (b : Bool) : l b ≫ e.hom = p K i b := by
    change (p K i b ≫ e.inv) ≫ e.hom = p K i b
    rw [Category.assoc,e.inv_hom_id,Category.comp_id]
  have hv (b : Bool) : (originalOldFibreSpecCoefficient (p K i b)).hom s =
      (originalOldFibreSpecCoefficient (l b)).hom v := by
    rw [← hl b]
    change ((l b ≫ e.hom).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).hom).hom s = _
    rw [Scheme.Hom.comp_appTop]
    rfl
  obtain ⟨c,hc⟩ := original_old_Ei_global_functions_same_scalar_at_all_actual_Kpoints K i C v
  exact (hv false).trans ((hc (l false) (hk false)).trans
    (((hc (l true) (hk true)).symm).trans (hv true).symm))
end EPIPaperISexticProj.E0AlgebraicSpecialization
