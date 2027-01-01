import BiranIIAffineBaseChangeSpec

namespace BiranII
open AlgebraicGeometry CategoryTheory Limits
noncomputable section
universe u
variable {A : Type u} [CommRing A] [IsDomain A]
  (I : Ideal A) (a s : A) (ha : a ∈ I) (ha0 : a ≠ 0) (hs0 : s ≠ 0)

theorem affineChartBaseChange_isPullback :
    IsPullback
      (Spec.map (CommRingCat.ofHom (affineChartChange_oldToTarget I a s ha ha0 hs0).toRingHom))
      (Spec.map (CommRingCat.ofHom
        (algebraMap (Localization.Away s) (affineChartChangeTarget I a s))))
      (Spec.map (CommRingCat.ofHom (algebraMap A (affineChartRing I a))))
      (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away s)))) := by
  let e := affineChartBaseChangeSpecIso I a s ha ha0 hs0
  have hf := affineChartBaseChangeSpecIso_fst I a s ha ha0 hs0
  have hg := affineChartBaseChangeSpecIso_snd I a s ha ha0 hs0
  refine IsPullback.of_iso_pullback ⟨?_⟩ e hf hg
  rw [← hf, ← hg, Category.assoc, Category.assoc, pullback.condition]

end
end BiranII
