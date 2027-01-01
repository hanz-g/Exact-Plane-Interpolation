import EPIPaperISexticOriginalY0NamedChartScheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! The actual plane arrow attached to the original homogeneous quotient T/J
is a closed immersion. Work on the canonical standard affine cover of the
actual plane. The three original Yᵢ are members of this cover. This
does not use, or assert anything about, the glued map from the source. -/
noncomputable section

namespace EPIPaperISexticProj
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]

private abbrev q := literalSexticGradedQuotientHom K

private theorem qIrrelevant :
    HomogeneousIdeal.irrelevant (literalSexticQuotientPiece K) ≤
      (HomogeneousIdeal.irrelevant (planeGrade K)).map (q K) :=
  HomogeneousIdeal.irrelevant_le_map_of_surjective (q K) (literalSexticGradedQuotientHom_surjective K)

def literalSexticOriginalQuotientStdMap (s : SexticPlanePoly K) :
    Spec (CommRingCat.of (Away (literalSexticQuotientPiece K) (q K s))) ⟶
      Spec (CommRingCat.of (Away (planeGrade K) s)) :=
  Spec.map (CommRingCat.ofHom (Away.map (q K) s))

theorem literalSexticOriginalQuotientStdMap_isClosedImmersion
    (s : SexticPlanePoly K) {d : ℕ} (hs : s ∈ planeGrade K d) :
    IsClosedImmersion (literalSexticOriginalQuotientStdMap K s) :=
  IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (Away.map (q K) s))
    (Away.map_surjective (literalSexticGradedQuotientHom_surjective K) hs)

theorem literalSexticOriginalQuotientStd_isPullback
    (s : SexticPlanePoly K) {d : ℕ} (hs : s ∈ planeGrade K d) (hd : 0 < d) :
    IsPullback (literalSexticOriginalQuotientStdMap K s)
      (Proj.awayι (literalSexticQuotientPiece K) (q K s) ((q K).map_mem hs) hd)
      (Proj.awayι (planeGrade K) s hs hd)
      (literalSexticOriginalQuotientToPlane K) := by
  let ιq := Proj.awayι (literalSexticQuotientPiece K) (q K s) ((q K).map_mem hs) hd
  let ιp := Proj.awayι (planeGrade K) s hs hd
  let j := literalSexticOriginalQuotientToPlane K
  have hcomm : ιq ≫ j = literalSexticOriginalQuotientStdMap K s ≫ ιp :=
    Proj.awayι_comp_map (q K) (qIrrelevant K) hd s hs
  have hpre : j ⁻¹ᵁ ιp.opensRange = ιq.opensRange := by
    change j ⁻¹ᵁ (Proj.awayι (planeGrade K) s hs hd).opensRange =
      (Proj.awayι (literalSexticQuotientPiece K) (q K s) ((q K).map_mem hs) hd).opensRange
    rw [Proj.opensRange_awayι, Proj.opensRange_awayι]
    exact Proj.map_preimage_basicOpen (q K) (qIrrelevant K) s
  exact IsOpenImmersion.isPullback (literalSexticOriginalQuotientStdMap K s) ιq ιp j hcomm hpre

theorem literalSexticOriginalQuotientStd_baseChange_isClosedImmersion
    (s : SexticPlanePoly K) {d : ℕ} (hs : s ∈ planeGrade K d) (hd : 0 < d) :
    IsClosedImmersion (pullback.snd (literalSexticOriginalQuotientToPlane K)
      (Proj.awayι (planeGrade K) s hs hd)) := by
  let h := (literalSexticOriginalQuotientStd_isPullback K s hs hd).flip
  let _ : IsClosedImmersion (literalSexticOriginalQuotientStdMap K s) :=
    literalSexticOriginalQuotientStdMap_isClosedImmersion K s hs
  have hm : IsClosedImmersion (h.isoPullback.inv ≫ literalSexticOriginalQuotientStdMap K s) :=
    inferInstance
  exact (congrArg (fun f => IsClosedImmersion f) h.isoPullback_inv_snd).mp hm

theorem literalSexticOriginalQuotientToPlane_isClosedImmersion :
    IsClosedImmersion (literalSexticOriginalQuotientToPlane K) := by
  apply (IsZariskiLocalAtTarget.iff_of_openCover (P := @IsClosedImmersion)
    (f := literalSexticOriginalQuotientToPlane K) ((Proj.affineOpenCover (planeGrade K)).openCover)).mpr
  rintro ⟨⟨d, hd⟩, ⟨s, hs⟩⟩
  exact literalSexticOriginalQuotientStd_baseChange_isClosedImmersion K s hs hd

end EPIPaperISexticProj
