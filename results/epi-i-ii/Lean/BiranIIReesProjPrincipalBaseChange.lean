import BiranIIReesAffineSchemeCharts
import BiranIIAffineBaseChangeIsPullback
import BiranIIActualReesSpecCover
import BiranIIExplicitChartPullback

/-! Global Rees-Proj compatibility with restriction to the actual principal open of the base. No
finite-generation hypotheses. -/
namespace BiranII
open AlgebraicGeometry CategoryTheory Limits
noncomputable section
universe u
variable {A : Type u} [CommRing A] (I : Ideal A)

def reesNonzeroAffineBlowupCover : (Proj (ReesG I)).OpenCover :=
  Scheme.Cover.mkOfCovers (actualReesIndex I)
    (fun t => Spec (.of (affineChartRing I t.val)))
    (fun t => reesAffineBlowupOpenArrow I t.property.1)
    (by
      intro x
      let U : actualReesIndex I → (Proj (ReesG I)).Opens :=
        fun t => Proj.basicOpen (ReesG I) (actualReesMonomial I t)
      have hU : (⨆ t, U t) = ⊤ := nonzero_rees_charts_cover I
      have hx : x ∈ ⨆ t, U t := hU.symm ▸
        (show x ∈ (⊤ : (Proj (ReesG I)).Opens) from trivial)
      obtain ⟨t, ht⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
      have himg : x ∈ (reesAffineBlowupOpenArrow I t.property.1).opensRange := by
        rw [reesAffineBlowupOpenArrow_opensRange]
        exact ht
      exact ⟨t, Scheme.Hom.mem_opensRange.mp himg⟩)
    (fun t => reesAffineBlowupOpenArrow_isOpenImmersion I t.property.1)

private theorem reesNonzeroAffineBlowupCover_arrow (t : actualReesIndex I) :
    (reesNonzeroAffineBlowupCover I).f t = reesAffineBlowupOpenArrow I t.property.1 := rfl


variable [IsDomain A] (s : A)

theorem reesProjPrincipalBaseChange_isPullback (hs0 : s ≠ 0) :
    IsPullback (reesCoefficientProjMap I (algebraMap A (Localization.Away s)))
      (reesProjToBaseSpec (affineChartChangeIdeal I s))
      (reesProjToBaseSpec I)
      (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away s)))) := by
  apply schemeIsPullbackOfExplicitCharts _ _ _ _ (reesNonzeroAffineBlowupCover I)
  intro t
  let S := Localization.Away s
  let a := t.val
  have ha : a ∈ I := t.property.1
  have ha0 : a ≠ 0 := t.property.2
  let aS : S := algebraMap A S a
  let J := affineChartChangeIdeal I s
  have haS : aS ∈ J := Ideal.mem_map_of_mem (algebraMap A S) ha
  have haS0 : aS ≠ 0 := by
    intro h
    exact ha0 (affineChartChange_away_coeff_injective s hs0 (h.trans (map_zero _).symm))
  let D := affineChartChangeTarget I a s
  let v := Spec.map (CommRingCat.ofHom (affineChartChange_oldToTarget I a s ha ha0 hs0).toRingHom)
  let w := reesAffineBlowupOpenArrow J haS
  let j := reesAffineBlowupOpenArrow I ha
  let p := reesCoefficientProjMap I (algebraMap A S)
  let q := reesProjToBaseSpec J
  let _ : IsOpenImmersion j := reesAffineBlowupOpenArrow_isOpenImmersion I ha
  let _ : IsOpenImmersion w := reesAffineBlowupOpenArrow_isOpenImmersion J haS
  have hPreimage : IsPullback v w j p := by
    apply IsOpenImmersion.isPullback
    · exact reesAffineBlowupOpenArrow_change I ha s ha0 hs0
    · have hj : j.opensRange = Proj.basicOpen (ReesG I) (reesAlgebra.monomialDegreeOne ha) :=
        reesAffineBlowupOpenArrow_opensRange I ha
      have hw : w.opensRange = Proj.basicOpen (ReesG J) (reesAlgebra.monomialDegreeOne haS) :=
        reesAffineBlowupOpenArrow_opensRange J haS
      have hp := reesCoefficientProjMap_preimage I (algebraMap A S) a ha
      exact (congrArg (fun V : (Proj (ReesG I)).Opens => p ⁻¹ᵁ V) hj).trans (hp.trans hw.symm)
  have hLocal : IsPullback v (w ≫ q) (j ≫ reesProjToBaseSpec I)
      (Spec.map (CommRingCat.ofHom (algebraMap A S))) := by
    have hOld : j ≫ reesProjToBaseSpec I =
        Spec.map (CommRingCat.ofHom (algebraMap A (affineChartRing I a))) :=
      reesAffineBlowupOpenArrow_base I ha ha0
    have hNew : w ≫ q =
        Spec.map (CommRingCat.ofHom (algebraMap S (affineChartRing J aS))) :=
      reesAffineBlowupOpenArrow_base J haS haS0
    rw [hOld, hNew]
    exact affineChartBaseChange_isPullback I a s ha ha0 hs0
  exact ⟨Spec (.of D), v, w, hPreimage, hLocal⟩


end
end BiranII
