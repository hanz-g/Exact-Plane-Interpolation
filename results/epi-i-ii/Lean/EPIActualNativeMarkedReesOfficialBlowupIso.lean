import EPIActualSamePhysicalCutChartsIso
import TauCeti.AlgebraicGeometry.Blowup.IdealSheaf
import TauCeti.AlgebraicGeometry.Blowup.Restriction

/-! The marked native Rees glues used by the original families are not
a different blowup: their actual affine Rees and off-centre Cartesian
corners agree with the official ideal-sheaf blowup. The existing strict
same-corners gluer identifies them over the original base. -/
namespace EPI.ActualNativeMarkedReesOfficialBlowupIso
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits reesAlgebra
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.ActualSamePhysicalCutChartsIso
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u w

variable {X Z : Scheme.{u}} {ν : Type w} [Finite ν]
variable (I : X.IdealSheafData)
variable (V : ν → X.affineOpens) (W : X.Opens)
variable (z : Z ⟶ X)
variable (chart : ∀ a : ν, Proj (grade (I.ideal (V a))) ⟶ Z)
variable (off : W.toScheme ⟶ Z)

/-- Compare on the SAME genuine marked affine Rees rings and the
actual common complement, then glue over the original base. -/
theorem actual_native_marked_rees_iso_official_blowup
    (hChart : ∀ a : ν, IsPullback
      (Proj.toSpecCoeff (grade (I.ideal (V a))) ≫ (V a).property.isoSpec.inv)
      (chart a) (V a).val.ι z)
    (hOff : IsPullback (𝟙 W.toScheme) off W.ι z)
    (hDisj : Disjoint (W : Set X) (I.support : Set X))
    (hCover : W ⊔ (⨆ a, (V a).val) = ⊤)
    (hSep : ∀ a b, a ≠ b → (V a).val ⊓ (V b).val ≤ W) :
    ∃ E : Z ≅ I.blowup, E.hom ≫ I.blowupToBase = z ∧
      ∀ a : ν, chart a ≫ E.hom = I.blowupChart (V a).property := by
  let b := I.blowupToBase
  let : IsIso (b ∣_ W) := I.isIso_blowupToBase_restrict_of_disjoint_support hDisj
  let e : W.toScheme ≅ (b ⁻¹ᵁ W).toScheme := (asIso (b ∣_ W)).symm
  let off' : W.toScheme ⟶ I.blowup := e.hom ≫ (b ⁻¹ᵁ W).ι
  have he : e.hom ≫ (b ∣_ W) = 𝟙 W.toScheme := (asIso (b ∣_ W)).inv_hom_id
  have hOff' : IsPullback (𝟙 W.toScheme) off' W.ι b := by
    refine (isPullback_morphismRestrict b W).of_iso' e (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (he.trans (Category.id_comp _).symm) ?_ ?_ ?_
    · exact (Category.comp_id _).symm
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
  let U : ν → X.Opens := fun a => (V a).val
  let j (a : ν) : (U a).toScheme ⟶ X := (U a).ι
  let p (a : ν) : Proj (grade (I.ideal (V a))) ⟶ (U a).toScheme :=
    Proj.toSpecCoeff (grade (I.ideal (V a))) ≫ (V a).property.isoSpec.inv
  let chart' (a : ν) : Proj (grade (I.ideal (V a))) ⟶ I.blowup :=
    I.blowupChart (V a).property
  have hOpen (a : ν) : IsOpenImmersion (j a) := inferInstance
  have hRange (a : ν) : Set.range (j a) = (U a : Set X) := Scheme.Opens.range_ι _
  have hChart' (a : ν) : IsPullback (p a) (chart' a) (j a) b :=
    I.isPullback_blowupChart (V a).property
  obtain ⟨E,hE,hMarks,_hOffE⟩ := actual_two_physical_cut_models_iso_of_same_corners
    U W z b j p chart chart' off off' hOpen hRange hChart hChart' hOff hOff' hCover hSep
  exact ⟨E,hE,hMarks⟩

end
end EPI.ActualNativeMarkedReesOfficialBlowupIso
