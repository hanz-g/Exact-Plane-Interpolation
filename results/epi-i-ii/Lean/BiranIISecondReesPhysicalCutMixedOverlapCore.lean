import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! The mixed transition on a cut overlap, reconstructed from the actual
closed Cartesian charts. The resulting map to the closed total is the
same as the off-chart inclusion, not a fresh choice of transition. -/
namespace BiranII.SecondReesPhysicalCutMixedOverlapCore
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

variable {F Z P : Scheme.{u}} (b : Z ⟶ F)
variable (W U O : F.Opens) (hO : O ≤ W) (hU : O ≤ U)
variable (off : W.toScheme ⟶ Z) (j : P ⟶ Z) (p : P ⟶ U.toScheme)
variable (Hoff : IsPullback (𝟙 W.toScheme) off W.ι b)
variable (Hj : IsPullback p j U.ι b)

include Hoff Hj in
theorem physical_cut_mixed_overlap_transition :
    ∃ γ : O.toScheme ⟶ P,
      IsPullback γ (𝟙 O.toScheme) p (F.homOfLE hU) ∧
      γ ≫ j = F.homOfLE hO ≫ off := by
  let iOW : O.toScheme ⟶ W.toScheme := F.homOfLE hO
  let iOU : O.toScheme ⟶ U.toScheme := F.homOfLE hU
  let k : O.toScheme ⟶ Z := iOW ≫ off
  have hOW : iOW ≫ W.ι = O.ι := F.homOfLE_ι hO
  have hOU : iOU ≫ U.ι = O.ι := F.homOfLE_ι hU
  have HOff' : IsPullback (𝟙 O.toScheme) k O.ι b := by
    have Hp : IsPullback (𝟙 O.toScheme) iOW iOW (𝟙 W.toScheme) :=
      (IsPullback.id_vert iOW).flip
    have H := Hp.paste_vert Hoff
    exact hOW ▸ H
  let T : Scheme.{u} := pullback p iOU
  let a : T ⟶ P := pullback.fst p iOU
  let v : T ⟶ O.toScheme := pullback.snd p iOU
  have HT : IsPullback a v p iOU := IsPullback.of_hasPullback p iOU
  have HT' : IsPullback (a ≫ j) v b O.ι := by
    have H := HT.paste_horiz Hj.flip
    exact hOU ▸ H
  let e : T ≅ O.toScheme := HT'.isoIsPullback _ _ HOff'.flip
  have heV : e.hom = v :=
    (Category.comp_id e.hom).symm.trans (HT'.isoIsPullback_hom_snd _ _ HOff'.flip)
  have heAj : e.hom ≫ k = a ≫ j := HT'.isoIsPullback_hom_fst _ _ HOff'.flip
  let γ : O.toScheme ⟶ P := e.inv ≫ a
  have hγ : γ ≫ j = k := by
    change (e.inv ≫ a) ≫ j = k
    rw [Category.assoc, ← heAj, ← Category.assoc, e.inv_hom_id, Category.id_comp]
  have hV : e.inv ≫ v = 𝟙 O.toScheme := by
    rw [← heV, e.inv_hom_id]
  refine ⟨γ, ?_, hγ⟩
  refine HT.of_iso' e.symm (Iso.refl P) (Iso.refl O.toScheme) (Iso.refl U.toScheme) ?_ ?_ ?_ ?_
  · change γ = γ ≫ 𝟙 P
    exact (Category.comp_id γ).symm
  · change e.inv ≫ v = 𝟙 O.toScheme ≫ 𝟙 O.toScheme
    exact hV.trans (Category.comp_id _).symm
  · exact (Category.id_comp p).trans (Category.comp_id p).symm
  · exact (Category.id_comp iOU).trans (Category.comp_id iOU).symm

end
end BiranII.SecondReesPhysicalCutMixedOverlapCore
