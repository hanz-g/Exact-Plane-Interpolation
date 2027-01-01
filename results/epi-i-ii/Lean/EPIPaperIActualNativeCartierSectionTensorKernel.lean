import EPIIdealImage
import TauCeti.AlgebraicGeometry.LineBundle.BaseIdeal.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Epimorphism
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree

namespace EPI.NativeCartierSection
/-! Exact multiplication by a Cartier section: the native section map factors through the actual zero ideal, and its global image is the actual zero restriction kernel. This uses the canonical image-ideal epimorphism, not an arbitrary Picard-class isomorphism. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory BraidedCategory
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
universe u
variable {X : Scheme.{u}}

open EPI.Incidence.Coble.Hartogs

theorem actual_native_cartier_section_left_tensor_factor
    (L : InvertibleSheaf X) (z : Γ(L.obj,⊤))
    (hI : (L.zeroIdealSheaf z).IsEffectiveCartier) (N : X.Modules) :
    ∃ e : N ≅ (L.obj ⊗ N) ⊗ (L.zeroIdealSheaf z).sheaf,
      e.hom ≫ includeIdeal (L.obj ⊗ N) (L.zeroIdealSheaf z) =
        (λ_ N).inv ≫ (L.obj.unitHomEquivTop.symm z : 𝟙_ X.Modules ⟶ L.obj) ▷ N := by
  rw [L.zeroIdealSheaf_eq_imageIdealSheaf_dualEvaluation] at hI ⊢
  let s : 𝟙_ X.Modules ⟶ L.obj := L.obj.unitHomEquivTop.symm z
  let J := (L.dualEvaluation s).imageIdealSheaf
  have hJ : J.IsEffectiveCartier := hI
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X J.sheaf :=
    hJ.isInvertible_sheaf
  have : IsIso (L.toImageIdealSheafTensor s) :=
    Scheme.Modules.Hom.isIso_of_epi_of_isInvertible _
  let q : (𝟙_ X.Modules) ≅ J.sheaf ⊗ L.obj := asIso (L.toImageIdealSheafTensor s)
  have hq : q.hom ≫ J.sheafιUnit ▷ L.obj ≫ (λ_ L.obj).hom = s :=
    L.toImageIdealSheafTensor_comp s
  let e : N ≅ (L.obj ⊗ N) ⊗ J.sheaf :=
    (λ_ N).symm ≪≫ whiskerRightIso q N ≪≫ α_ J.sheaf L.obj N ≪≫ β_ J.sheaf (L.obj ⊗ N)
  have hB : (β_ J.sheaf (L.obj ⊗ N)).hom ≫ includeIdeal (L.obj ⊗ N) J =
      J.sheafιUnit ▷ (L.obj ⊗ N) ≫ (λ_ (L.obj ⊗ N)).hom := by
    change (β_ J.sheaf (L.obj ⊗ N)).hom ≫ (L.obj ⊗ N) ◁ J.sheafιUnit ≫ (ρ_ (L.obj ⊗ N)).hom =
      J.sheafιUnit ▷ (L.obj ⊗ N) ≫ (λ_ (L.obj ⊗ N)).hom
    rw [← braiding_naturality_left_assoc, braiding_tensorUnit_left]
    simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  have hA : (α_ J.sheaf L.obj N).hom ≫ J.sheafιUnit ▷ (L.obj ⊗ N) ≫ (λ_ (L.obj ⊗ N)).hom =
      J.sheafιUnit ▷ L.obj ▷ N ≫ (λ_ L.obj).hom ▷ N := by
    rw [← associator_naturality_left_assoc,← leftUnitor_whiskerRight]
  have hW : q.hom ▷ N ≫ J.sheafιUnit ▷ L.obj ▷ N ≫ (λ_ L.obj).hom ▷ N =
      s ▷ N := by
    rw [← comp_whiskerRight_assoc,← comp_whiskerRight,Category.assoc,hq]
  refine ⟨e,?_⟩
  simp only [e,Iso.trans_hom,Iso.symm_hom,whiskerRightIso_hom,Category.assoc]
  rw [hB,hA,hW]
  rfl

/-- The left tensor morphism is the actual native product of sections, with the section of
the first factor on the left; this is the order of right-associated tensor powers. -/
theorem actual_native_left_section_tensor_app
    (L N : X.Modules) (z : Γ(L,⊤)) (x : Γ(N,⊤)) :
    (((λ_ N).inv ≫ (L.unitHomEquivTop.symm z : 𝟙_ X.Modules ⟶ L) ▷ N).app ⊤) x =
      tmulRight L x z := by
  let s : 𝟙_ X.Modules ⟶ L := L.unitHomEquivTop.symm z
  have h₁ : (λ_ N).hom.app ⊤
      (tmulRight (𝟙_ X.Modules) x (1 : Γ(X,⊤))) = x :=
    (leftUnitor_hom_app_tmulRight (1 : Γ(X,⊤)) x).trans (one_smul _ _)
  have h₂ : (λ_ N).inv.app ⊤ x =
      tmulRight (𝟙_ X.Modules) x (1 : Γ(X,⊤)) := by
    conv_lhs => rw [← h₁]
    rw [← ConcreteCategory.comp_apply,← Scheme.Modules.Hom.comp_app,
      Iso.hom_inv_id,Scheme.Modules.Hom.id_app]
    rfl
  have hs : s.app ⊤ (1 : Γ(X,⊤)) = z := by
    change L.unitHomEquivTop s = z
    exact L.unitHomEquivTop.apply_symm_apply z
  change (((λ_ N).inv ≫ s ▷ N).app ⊤) x = _
  rw [Scheme.Modules.Hom.comp_app,ConcreteCategory.comp_apply,h₂]
  exact (whiskerRight_app_tmulRight (F:=𝟙_ X.Modules) (L:=N) (U:=⊤) s x (1 : Γ(X,⊤))).trans (congrArg (tmulRight L x) hs)

/-- Multiplication by a Cartier section is exactly the actual kernel of restriction to its
zero scheme, with a unique preimage in ordinary global sections of the preceding line. -/
theorem actual_native_cartier_section_tensor_kernel
    (L N : InvertibleSheaf X) (z : Γ(L.obj,⊤))
    (hI : (L.zeroIdealSheaf z).IsEffectiveCartier)
    (w : Γ(L.obj ⊗ N.obj,⊤)) :
    (L.zeroIdealSheaf z).subschemeι.pullbackSections (L.obj ⊗ N.obj) ⊤ w = 0 ↔
      ∃! x : Γ(N.obj,⊤), tmulRight L.obj x z = w := by
  let I := L.zeroIdealSheaf z
  let Q : X.Modules := L.obj ⊗ N.obj
  obtain ⟨e,he⟩ := actual_native_cartier_section_left_tensor_factor L z hI N.obj
  have hRead (x : Γ(N.obj,⊤)) :
      (includeIdeal Q I).app ⊤ (e.hom.app ⊤ x) = tmulRight L.obj x z := by
    rw [← ConcreteCategory.comp_apply,← Scheme.Modules.Hom.comp_app]
    exact (congrArg (fun φ : N.obj ⟶ Q => φ.app ⊤ x) he).trans
      (actual_native_left_section_tensor_app L.obj N.obj z x)
  have hEH (r : Γ(Q ⊗ I.sheaf,⊤)) : e.hom.app ⊤ (e.inv.app ⊤ r) = r := by
    rw [← ConcreteCategory.comp_apply,← Scheme.Modules.Hom.comp_app,
      e.inv_hom_id,Scheme.Modules.Hom.id_app]
    rfl
  have hHE (x : Γ(N.obj,⊤)) : e.inv.app ⊤ (e.hom.app ⊤ x) = x := by
    rw [← ConcreteCategory.comp_apply,← Scheme.Modules.Hom.comp_app,
      e.hom_inv_id,Scheme.Modules.Hom.id_app]
    rfl
  constructor
  · intro h
    let P : InvertibleSheaf X := ⟨Q,inferInstance⟩
    obtain ⟨r,hr,hu⟩ := lift_ideal I ((InvertibleSheaf.toFiniteLocallyFree X).obj P) w h
    refine ⟨e.inv.app ⊤ r,?_,?_⟩
    · exact (hRead _).symm.trans ((congrArg (fun r' : Γ(Q ⊗ I.sheaf,⊤) => (includeIdeal Q I).app ⊤ r') (hEH r)).trans hr)
    · intro x hx
      have hx' : e.hom.app ⊤ x = r := hu _ ((hRead x).trans hx)
      exact (hHE x).symm.trans (congrArg (fun r' : Γ(Q ⊗ I.sheaf,⊤) => e.inv.app ⊤ r') hx')
  · rintro ⟨x,hx,_⟩
    have h := include_zero Q I (e.hom.app ⊤ x)
    rwa [(hRead x).trans hx] at h

end
end EPI.NativeCartierSection
