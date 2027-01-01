import TauCeti.RingTheory.ReesAlgebra.Grading
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.Restrict

/-! Properness used on the actual affine Rees charts. The finite-type
input needs only the genuine finite generation of the center ideal. -/
namespace BiranII.SecondRelativeReesProperCore
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

theorem second_rees_toSpecCoeff_isProper_of_fg {B : Type u} [CommRing B]
    (J : Ideal B) (hJ : J.FG) :
    IsProper (Proj.toSpecCoeff (R := B) (reesAlgebra.grade J)) := by
  have hsurj : Function.Surjective (algebraMap B (reesAlgebra.grade J 0)) := by
    intro x
    obtain ⟨r, hr⟩ := (reesAlgebra.gradeZeroEquiv J).surjective x
    exact ⟨r, (reesAlgebra.gradeZeroEquiv_apply J r).symm.trans hr⟩
  let _ : Algebra.FiniteType B (reesAlgebra J) := reesAlgebra.finiteType_of_fg hJ
  let _ : Algebra.IsIntegral B (reesAlgebra.grade J 0) :=
    Algebra.isIntegral_of_surjective hsurj
  infer_instance

theorem second_rees_restriction_isProper_of_chart {T X Z : Scheme.{u}}
    (b : Z ⟶ X) (U : X.Opens) {p : T ⟶ U.toScheme} {j : T ⟶ Z}
    (H : IsPullback p j U.ι b) (hp : IsProper p) :
    IsProper (b ∣_ U) := by
  let Hr := isPullback_morphismRestrict b U
  let e : T ≅ (b ⁻¹ᵁ U).toScheme := H.isoIsPullback _ _ Hr
  have he : e.hom ≫ (b ∣_ U) = p := H.isoIsPullback_hom_fst _ _ Hr
  have he' : IsProper (e.hom ≫ (b ∣_ U)) :=
    Eq.mpr (congrArg (fun m : T ⟶ U.toScheme => IsProper m) he) hp
  exact (MorphismProperty.cancel_left_of_respectsIso
    (@IsProper : MorphismProperty Scheme.{u}) e.hom (b ∣_ U)).mp he'

theorem second_rees_isProper_of_actual_marked_cover {X Z : Scheme.{u}} {ν : Type w}
    {P : ν → Scheme.{u}} (b : Z ⟶ X) (U : ν → X.Opens) (W : X.Opens)
    (hCover : W ⊔ (⨆ i, U i) = ⊤)
    (p : ∀ i, P i ⟶ (U i).toScheme) (j : ∀ i, P i ⟶ Z) (off : W.toScheme ⟶ Z)
    (H : ∀ i, IsPullback (p i) (j i) (U i).ι b)
    (Hoff : IsPullback (𝟙 W.toScheme) off W.ι b)
    (hProp : ∀ i, IsProper (p i)) : IsProper b := by
  let op : Option ν → X.Opens := fun i => match i with | none => W | some j => U j
  have hSup : (⨆ i, op i) = W ⊔ (⨆ i, U i) := by
    apply le_antisymm
    · apply iSup_le
      intro i
      cases i with
      | none => exact le_sup_left
      | some i => exact (le_iSup U i).trans le_sup_right
    · apply sup_le
      · exact le_iSup op none
      · apply iSup_le
        intro i
        exact le_iSup op (some i)
  apply (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsProper) (f := b) op
    (hSup.trans hCover)).mpr
  intro i
  cases i with
  | none =>
    exact second_rees_restriction_isProper_of_chart b W Hoff
      (inferInstance : IsProper (𝟙 W.toScheme))
  | some i => exact second_rees_restriction_isProper_of_chart b (U i) (H i) (hProp i)

end
end BiranII.SecondRelativeReesProperCore
