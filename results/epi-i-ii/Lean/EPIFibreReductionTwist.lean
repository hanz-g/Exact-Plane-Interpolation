import EPIFibreReductionRow

/-! Tensor the reduction row and all its parameter arrows by one invertible sheaf. -/
namespace EPI.ExtRow
open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open EPI.ActualNormalConnecting Thickening
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v
variable {X Y : Scheme.{u}} {ι : Type v} {A B : X.Modules}
  (i : Y ⟶ X) (M : InvertibleSheaf X)

theorem Generates.tensor {P Q : X.Modules} {d : ι → (P ⟶ Q)} (h : Generates d) :
    Generates (fun j => (tensorLeft M.obj).map (d j)) :=
  h.map (M.tensorRightDualEquivalence.symm.toAdjunction.ofNatIsoLeft
    (BraidedCategory.tensorLeftIsoTensorRight M.obj).symm)

theorem Generates.pre {C : Type*} [Category* C] {P Q R : C}
    {d : ι → (P ⟶ Q)} (h : Generates d) (p : R ⟶ P) [Epi p] :
    Generates (fun j => p ≫ d j) := by
  intro T a b hab
  exact h a b fun j => (cancel_epi p).mp ((Category.assoc p (d j) a).symm.trans
    ((hab j).trans (Category.assoc p (d j) b)))

variable [IsClosedImmersion i]
abbrev reducedLine := M.obj ⊗ central i
abbrev paramIdeal := M.obj ⊗ firstIdeal i
abbrev reduceLine : M.obj ⟶ reducedLine i M := (ρ_ M.obj).inv ≫ (tensorLeft M.obj).map (quotient i)

def lineRow : ExtRow (paramIdeal i M) (reducedLine i M) where
  E := M.obj
  i := (tensorLeft M.obj).map (firstInclusion i) ≫ (ρ_ M.obj).hom
  p := reduceLine i M
  w := by
    unfold reduceLine firstInclusion
    rw [Category.assoc,Iso.hom_inv_id_assoc,← Functor.map_comp,Limits.kernel.condition,Functor.map_zero]
  short := by
    have hm : Mono (firstInclusion i ▷ M.obj) := by
      have e := M.tensorRightDualEquivalence.inverse.map_mono (firstInclusion i)
      rw [InvertibleSheaf.tensorRightDualEquivalence_inverse] at e
      exact e
    have hi : Mono ((tensorLeft M.obj).map (firstInclusion i)) :=
      mono_of_mono_fac (BraidedCategory.braiding_naturality_right M.obj (firstInclusion i))
    let S := (reductionRow i).sc.map (tensorLeft M.obj)
    have h : S.ShortExact := (reductionRow i).map_short_of_mono _ hi
    refine ShortComplex.shortExact_of_iso
      (ShortComplex.isoMk (S₁ := S) (Iso.refl _) (ρ_ M.obj) (Iso.refl _) ?_ ?_) h
    · rw [Iso.refl_hom,Category.id_comp]; rfl
    · exact ((ρ_ M.obj).hom_inv_id_assoc ((tensorLeft M.obj).map (quotient i))).trans
        (Category.comp_id S.g).symm

theorem line_generators (s : ι → Γ(X,⊤))
    (h : i.ker = Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range s))) :
    ∃ d : ι → ((lineRow i M).E ⟶ paramIdeal i M), Generates d ∧
      ∀ j, d j ≫ (lineRow i M).i = globalSectionsSmul M.obj (s j) := by
  obtain ⟨d,gd,hd⟩ := generators i s h
  have gt : Generates (fun j => (tensorLeft M.obj).map (d j)) := Generates.tensor M gd
  let p : M.obj ⟶ (tensorLeft M.obj).obj (reductionRow i).E := (ρ_ M.obj).inv
  have ep : Epi p := inferInstanceAs (Epi (ρ_ M.obj).inv)
  refine ⟨_,Generates.pre gt p,fun j => ?_⟩
  change ((ρ_ M.obj).inv ≫ (tensorLeft M.obj).map (d j)) ≫
    (tensorLeft M.obj).map (reductionRow i).i ≫ (ρ_ M.obj).hom = _
  rw [Category.assoc]
  erw [← (tensorLeft M.obj).map_comp_assoc (d j) (reductionRow i).i,hd]
  change (ρ_ M.obj).inv ≫ (tensorLeft M.obj).map (globalSectionsSmul (line X) (s j)) ≫
    (ρ_ M.obj).hom = _
  rw [scalar_tensor]
  exact ((globalSectionsSmul_naturality_assoc (ρ_ M.obj).inv (s j) (ρ_ M.obj).hom).symm.trans
    (by rw [Iso.inv_hom_id,Category.comp_id]))

end
end EPI.ExtRow
