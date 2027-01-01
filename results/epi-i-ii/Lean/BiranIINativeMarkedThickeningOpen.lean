import BiranIINativeOpenIdealContraction
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap

/-! Restrict the actual thickened closed mark to the open chart
containing its support. Same native ideal and actual scheme maps,
not an abstract point-scheme isomorphism. Thin proof of the two
needed facts from pinned open/ideal API. -/
namespace BiranII.NativeMarkedThickeningOpen
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Scheme.IdealSheafData
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_mark_kernel_comap_of_factor
    {Q U E : Scheme.{u}} (m : Q ⟶ E) [QuasiCompact m] (j : U ⟶ E) [IsOpenImmersion j]
    (n : Q ⟶ U) (h : n ≫ j = m) (d : ℕ) :
    (m.ker ^ d).comap j = n.ker ^ d := by
  have H : IsPullback n (𝟙 Q) j m :=
    IsPullback.of_vert_isIso_mono ⟨h.trans (Category.id_comp _).symm⟩
  have hK : m.ker.comap j = n.ker := by
    ext W : 2
    rw [ideal_comap_of_isOpenImmersion,
      Scheme.ker_ideal_of_isPullback_of_isOpenImmersion m n (𝟙 Q) j H]
  rw [comap_pow,hK]

theorem actual_native_mark_thickening_open_iso
    {Q U E : Scheme.{u}} (m : Q ⟶ E) [IsClosedImmersion m]
    (j : U ⟶ E) [IsOpenImmersion j] (n : Q ⟶ U) (h : n ≫ j = m) (d : ℕ) :
    let J := m.ker ^ d
    ∃ e : (J.comap j).subscheme ≅ J.subscheme,
      e.hom ≫ J.subschemeι = (J.comap j).subschemeι ≫ j := by
  intro J
  have hS : (J.support : Set E) ⊆ Set.range j := by
    cases d with
    | zero => simp [J]
    | succ d =>
      change ((m.ker ^ (d+1)).support : Set E) ⊆ Set.range j
      rw [support_pow_succ,Scheme.Hom.support_ker,
        m.isClosedEmbedding.isClosed_range.closure_eq]
      rintro _ ⟨z,rfl⟩
      exact ⟨n z,by simpa only [Scheme.Hom.comp_apply] using congrArg (fun (f : Q ⟶ E) => f z) h⟩
  let hR : Set.range J.subschemeι ⊆ Set.range j := J.range_subschemeι.symm ▸ hS
  let l := IsOpenImmersion.lift j J.subschemeι hR
  have hl : l ≫ j = J.subschemeι := IsOpenImmersion.lift_fac _ _ _
  have HP : IsPullback l (𝟙 J.subscheme) j J.subschemeι :=
    IsPullback.of_vert_isIso_mono ⟨hl.trans (Category.id_comp _).symm⟩
  let e := J.comapIso j ≪≫ HP.isoPullback.symm
  have he : e.hom ≫ l = (J.comap j).subschemeι := by
    change ((J.comapIso j).hom ≫ HP.isoPullback.inv) ≫ l = (J.comap j).subschemeι
    rw [Category.assoc,HP.isoPullback_inv_fst]
    exact J.comapIso_hom_fst j
  exact ⟨e,(congrArg (e.hom ≫ ·) hl.symm).trans
    ((Category.assoc e.hom l j).symm.trans (congrArg (· ≫ j) he))⟩

end
end BiranII.NativeMarkedThickeningOpen
