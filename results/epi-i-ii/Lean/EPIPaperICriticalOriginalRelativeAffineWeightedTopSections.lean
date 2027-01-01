import EPIPaperICriticalActualRelativeAffineReesGlobalSections
import EPIPaperICriticalOriginalRelativeNativeCutMarkedPower
import TauCeti.AlgebraicGeometry.IdealSheaf.Module

/-! Contract the original weighted ideal on Γ of the original full-DVR
affine Rees arm, using exactly its structural global coefficient map.
For necessity a genuine marked cut for every label suffices; for
sufficiency the true ideal is extended from the affine base. -/
namespace EPIPaperI.CriticalOriginalRelativeAffineWeightedTopSections
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalActualRelativeReesChart
open EPIPaperI.CriticalActualRelativeAffineReesGlobalSections
open EPIPaperI.CriticalOriginalRelativeNativeCutMarkedPower
open scoped AlgebraicGeometry BigOperators

set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]

def originalAffineReesWeightedIdeal (p : Marks k) (n : Fin 10 → ℕ) :
    (ActualRees p).IdealSheafData :=
  (Scheme.IdealSheafData.ofIdealTop
    ((∏ j : Fin 10, (mark p j) ^ n j).map
      (Scheme.ΓSpecIso (CommRingCat.of (Plane k))).inv.hom)).comap (projection p)

private theorem pull_actual_ideal_section_top {X Y : Scheme.{u}} (J : Y.IdealSheafData)
    (g : X ⟶ Y) (s : Γ(Y, ⊤)) (hs : s ∈ J.sections ⊤) :
    g.appTop s ∈ (J.comap g).sections ⊤ := by
  let b := (J.comapIso g).hom ≫ pullback.snd g J.subschemeι
  have hcomm : (J.comap g).subschemeι ≫ g = b ≫ J.subschemeι := by
    dsimp only [b]
    rw [← J.comapIso_hom_fst g, Category.assoc, Category.assoc, pullback.condition]
  have h :
      g.appTop ≫ (J.comap g).subschemeι.appTop = J.subschemeι.appTop ≫ b.appTop := by
    rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, hcomm]
  change (J.comap g).subschemeι.appTop (g.appTop s) = 0
  change J.subschemeι.appTop s = 0 at hs
  rw [← ConcreteCategory.comp_apply, h, ConcreteCategory.comp_apply, hs, map_zero]

private theorem actual_weighted_cut_comap (p : Marks k) (i : Fin 10) (a : Fin 2)
    (n : Fin 10 → ℕ) :
    (originalAffineReesWeightedIdeal p n).comap (cutInclusion p i a) =
      Scheme.IdealSheafData.ofIdealTop
        (((∏ j : Fin 10, (mark p j) ^ n j).map (cutCoeff p i a)).map
          (Scheme.ΓSpecIso (CommRingCat.of (Cut p i a))).inv.hom) := by
  unfold originalAffineReesWeightedIdeal
  rw [← Scheme.IdealSheafData.comap_comp, cutInclusion_projection]
  exact Scheme.IdealSheafData.comap_ofIdealTop_map_ΓSpecIso_inv
    (CommRingCat.ofHom (cutCoeff p i a)) (∏ j : Fin 10, (mark p j) ^ n j)

private theorem actual_top_coeff_read_cut (p : Marks k) (i : Fin 10) (a : Fin 2)
    (F : Plane k) :
    (cutInclusion p i a).appTop (actualTopCoeff p F) =
      (Scheme.ΓSpecIso (CommRingCat.of (Cut p i a))).inv (cutCoeff p i a F) := by
  let A := CommRingCat.of (Plane k)
  let B := CommRingCat.of (Cut p i a)
  let c : A ⟶ B := CommRingCat.ofHom (cutCoeff p i a)
  have h : (Scheme.ΓSpecIso A).inv ≫ (projection p).appTop ≫
      (cutInclusion p i a).appTop = c ≫ (Scheme.ΓSpecIso B).inv := by
    rw [← Scheme.Hom.comp_appTop, cutInclusion_projection,
      Scheme.ΓSpecIso_inv_naturality]
  exact congrArg (fun f : A ⟶ Γ(Spec B, ⊤) => f.hom F) h

theorem original_full_DVR_affine_weighted_top_coeff_iff (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (F : Plane k) :
    actualTopCoeff p F ∈ (originalAffineReesWeightedIdeal p n).sections ⊤ ↔
      F ∈ ∏ j : Fin 10, (mark p j) ^ n j := by
  constructor
  · intro h
    apply (original_weighted_product_mem_iff_all_same_mark_powers p hp n F).mpr
    intro i
    have hcut := pull_actual_ideal_section_top (originalAffineReesWeightedIdeal p n)
      (cutInclusion p i 0) (actualTopCoeff p F) h
    rw [actual_top_coeff_read_cut, actual_weighted_cut_comap,
      Scheme.IdealSheafData.sections_ofIdealTop_top] at hcut
    let e := (Scheme.ΓSpecIso (CommRingCat.of (Cut p i 0))).symm.commRingCatIsoToRingEquiv
    have hc : cutCoeff p i 0 F ∈ (∏ j : Fin 10, (mark p j) ^ n j).map (cutCoeff p i 0) :=
      (Ideal.apply_mem_of_equiv_iff (f := e)).mp hcut
    exact (original_cut_weighted_polynomial_iff_own_mark_power p hp i 0 n F).mp hc
  · intro h
    let J := originalAffineReesWeightedIdeal p n
    let I := (∏ j : Fin 10, (mark p j) ^ n j).map (actualTopCoeff p)
    have hJ : J = Scheme.IdealSheafData.ofIdealTop I := by
      unfold J originalAffineReesWeightedIdeal
      rw [Scheme.IdealSheafData.comap_ofIdealTop]
      exact congrArg (fun A : Ideal Γ(ActualRees p, ⊤) => Scheme.IdealSheafData.ofIdealTop A)
        (Ideal.map_map (Scheme.ΓSpecIso (CommRingCat.of (Plane k))).inv.hom (projection p).appTop.hom)
    have hle : I ≤ RingHom.ker J.subschemeι.appTop.hom := by
      apply (Scheme.IdealSheafData.ofIdealTop_le_ker_iff J.subschemeι I).mp
      rw [J.ker_subschemeι, ← hJ]
    exact hle (Ideal.mem_map_of_mem (actualTopCoeff p) h)

theorem original_full_DVR_affine_weighted_top_existsUnique (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ)
    (s : Γ(ActualRees p, ⊤)) (hs : s ∈ (originalAffineReesWeightedIdeal p n).sections ⊤) :
    ∃! F : Plane k, actualTopCoeff p F = s ∧ F ∈ ∏ j : Fin 10, (mark p j) ^ n j := by
  have hbij := original_relative_affine_rees_top_coeff_bijective p hp
  obtain ⟨F, hF⟩ := hbij.surjective s
  exact ⟨F, ⟨hF, (original_full_DVR_affine_weighted_top_coeff_iff p hp n F).mp (hF.symm ▸ hs)⟩,
    fun G hG => hbij.injective (hG.1.trans hF.symm)⟩

end
end EPIPaperI.CriticalOriginalRelativeAffineWeightedTopSections
