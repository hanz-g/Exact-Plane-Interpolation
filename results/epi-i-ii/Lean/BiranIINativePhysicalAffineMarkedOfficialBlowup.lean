import BiranIINativeAffineProjOfficialBlowupIso
import EPIActualSamePhysicalCutChartsIso
import TauCeti.AlgebraicGeometry.Blowup.Pullback
import TauCeti.AlgebraicGeometry.Blowup.Restriction

/-! Genuine actual native affine coefficient presentations of a physical
marked Rees cover are compared with the official ideal-sheaf blowup.
The given affine rings and ideals need not be definitional global
sections of the opens; the true affine isos and the pointwise
coefficient ideal equalities are retained. This splits only the
geometric gluing step from the original massive dependent input. -/
namespace BiranII.NativePhysicalAffineMarkedOfficialBlowup
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits reesAlgebra
open AlgebraicGeometry.Scheme.IdealSheafData
open BiranII.NativeAffineProjOfficialBlowupIso
open BiranII.SecondReesPhysicalCutChartData
open EPI.ActualSamePhysicalCutChartsIso
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

theorem actual_native_physical_affine_marked_official_blowup
    {F X : Scheme.{u}} {ι : Type w} [Finite ι]
    (J : F.IdealSheafData) (U : ι → F.Opens) (W : F.Opens)
    (b : X ⟶ F) (R : ι → Type u) [∀ i, CommRing (R i)]
    (m : ∀ i, Ideal (R i)) (jV : ∀ i, Spec (CommRingCat.of (R i)) ⟶ F)
    (ℓ : ∀ i, Proj (grade (m i)) ⟶ X) (off : W.toScheme ⟶ X)
    (T : PhysicalCutReesCharts U W b jV
      (fun i => Proj.toSpecCoeff (R := R i) (grade (m i))) ℓ off)
    (hIdeal : ∀ i, J.comap (jV i) =
      ofIdealTop ((m i).map (Scheme.ΓSpecIso (.of (R i))).inv.hom))
    (hW : W = J.support.compl)
    (hCover : W ⊔ (⨆ i, U i) = ⊤)
    (hSep : ∀ i j, i ≠ j → U i ⊓ U j ≤ W) :
    ∃ e : X ≅ J.blowup, e.hom ≫ J.blowupToBase = b := by
  classical
  let Jloc (i : ι) : (Spec (CommRingCat.of (R i))).IdealSheafData :=
    ofIdealTop ((m i).map (Scheme.ΓSpecIso (.of (R i))).inv.hom)
  let P (i : ι) := Proj (grade (m i))
  let q (i : ι) : P i ⟶ Spec (CommRingCat.of (R i)) :=
    Proj.toSpecCoeff (R := R i) (grade (m i))
  have hJ (i : ι) : Jloc i = J.comap (jV i) := (hIdeal i).symm
  have hIso (i : ι) : ∃ e : P i ≅ (Jloc i).blowup,
      e.hom ≫ (Jloc i).blowupToBase = q i ∧
      e.inv ≫ q i = (Jloc i).blowupToBase :=
    actual_native_affine_proj_official_blowup_iso (R i) (m i)
  choose e hE _hEinv using hIso
  let β (i : ι) : P i ⟶ J.blowup := (e i).hom ≫ J.blowupMapOfEq (hJ i)
  have hβ (i : ι) : IsPullback (q i) (β i) (jV i) J.blowupToBase := by
    let _ : IsOpenImmersion (jV i) := by
      rw [← T.affineFac i]
      infer_instance
    let _ : Flat (jV i) := inferInstance
    refine (J.isPullback_blowupMapOfEq_of_flat (hJ i)).of_iso'
      (e i) (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · exact (hE i).trans (Category.comp_id _).symm
    · exact (Category.comp_id _).symm
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
  let j (i : ι) : (U i).toScheme ⟶ F := (U i).ι
  let q0 (i : ι) : P i ⟶ (U i).toScheme := q i ≫ (T.affineIso i).hom
  have Hβ (i : ι) : IsPullback (q0 i) (β i) (j i) J.blowupToBase := by
    refine (hβ i).of_iso (Iso.refl _) (T.affineIso i) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · exact (Category.id_comp _).symm
    · simp
    · exact (Category.comp_id _).trans (T.affineFac i).symm
    · simp
  have hDisj : Disjoint (W : Set F) (J.support : Set F) := by
    apply Set.disjoint_left.mpr
    intro x hx hz
    rw [hW] at hx
    exact hx hz
  let b' := J.blowupToBase
  let _ : IsIso (b' ∣_ W) := J.isIso_blowupToBase_restrict_of_disjoint_support hDisj
  let d : W.toScheme ≅ (b' ⁻¹ᵁ W).toScheme := (asIso (b' ∣_ W)).symm
  let off' : W.toScheme ⟶ J.blowup := d.hom ≫ (b' ⁻¹ᵁ W).ι
  have hd : d.hom ≫ (b' ∣_ W) = 𝟙 W.toScheme := (asIso (b' ∣_ W)).inv_hom_id
  have HO' : IsPullback (𝟙 W.toScheme) off' W.ι b' := by
    refine (isPullback_morphismRestrict b' W).of_iso' d (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (hd.trans (Category.id_comp _).symm) ?_ ?_ ?_
    · exact (Category.comp_id _).symm
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
  have hOpen (i : ι) : IsOpenImmersion (j i) := inferInstance
  have hRange (i : ι) : Set.range (j i) = (U i : Set F) := Scheme.Opens.range_ι _
  obtain ⟨E,hBase,_hCharts,_hOffE⟩ :=
    actual_two_physical_cut_models_iso_of_same_corners
      U W b b' j q0 ℓ β off off' hOpen hRange T.cartesian Hβ T.offCartesian HO' hCover hSep
  exact ⟨E,hBase⟩

end
end BiranII.NativePhysicalAffineMarkedOfficialBlowup
