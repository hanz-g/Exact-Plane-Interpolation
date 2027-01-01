import EPIPaperICobleSecondBlowupNativeOverlap

/-! The literal two native Rees ratios remain reciprocal on any affine
scheme mapping to both charts by the same morphism to the Rees Proj. -/
noncomputable section
namespace EPI.ActualReesAffineSpecReciprocal
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII HomogeneousLocalization
set_option autoImplicit false
universe u

theorem actual_rees_affine_spec_ratios_mul
    {A : Type u} [CommRing A] (I : Ideal A) (t s : actualReesIndex I)
    (D : CommRingCat.{u})
    (l : Spec D ⟶ Spec (CommRingCat.of (actualReesChart I t)))
    (r : Spec D ⟶ Spec (CommRingCat.of (actualReesChart I s)))
    (h : l ≫ Proj.awayι (reesAlgebra.grade I) (actualReesMonomial I t)
          (reesAlgebra.monomialDegreeOne_mem_grade t.property.1) Nat.one_pos =
        r ≫ Proj.awayι (reesAlgebra.grade I) (actualReesMonomial I s)
          (reesAlgebra.monomialDegreeOne_mem_grade s.property.1) Nat.one_pos) :
    (Spec.preimage l).hom (reesChartRatio I t s) *
      (Spec.preimage r).hom (reesChartRatio I s t) = 1 := by
  let G := reesAlgebra.grade I
  let f := actualReesMonomial I t
  let g := actualReesMonomial I s
  let hf : f ∈ G 1 := reesAlgebra.monomialDegreeOne_mem_grade t.property.1
  let hg : g ∈ G 1 := reesAlgebra.monomialDegreeOne_mem_grade s.property.1
  let a := Proj.awayι G f hf Nat.one_pos
  let b := Proj.awayι G g hg Nat.one_pos
  let L := CommRingCat.of (reesOverlap I t s)
  let φ : CommRingCat.of (actualReesChart I t) ⟶ L :=
    CommRingCat.ofHom (reesOverlapLeftRing I t s)
  let ψ : CommRingCat.of (actualReesChart I s) ⟶ L :=
    CommRingCat.ofHom (EPIPaperI.CobleSecondBlowupChart.cobleSecondNativeOverlapRight I t s)
  let E : pullback a b ≅ Spec L := Proj.pullbackAwayιIso G hf Nat.one_pos hg Nat.one_pos rfl
  let k : Spec D ⟶ pullback a b := pullback.lift l r (show l ≫ a = r ≫ b from h)
  let w : Spec D ⟶ Spec L := k ≫ E.hom
  have ha : E.hom ≫ Spec.map φ = pullback.fst a b :=
    Proj.pullbackAwayιIso_hom_SpecMap_awayMap_left G hf Nat.one_pos hg Nat.one_pos rfl
  have hb : E.hom ≫ Spec.map ψ = pullback.snd a b :=
    Proj.pullbackAwayιIso_hom_SpecMap_awayMap_right G hf Nat.one_pos hg Nat.one_pos rfl
  have hkl : k ≫ pullback.fst a b = l := pullback.lift_fst _ _ _
  have hkr : k ≫ pullback.snd a b = r := pullback.lift_snd _ _ _
  have hl : w ≫ Spec.map φ = l :=
    (Category.assoc k E.hom (Spec.map φ)).trans ((congrArg (fun z => k ≫ z) ha).trans hkl)
  have hr : w ≫ Spec.map ψ = r :=
    (Category.assoc k E.hom (Spec.map ψ)).trans ((congrArg (fun z => k ≫ z) hb).trans hkr)
  have hL : φ ≫ Spec.preimage w = Spec.preimage l := by
    simpa only [Spec.preimage_comp, Spec.preimage_map] using congrArg Spec.preimage hl
  have hR : ψ ≫ Spec.preimage w = Spec.preimage r := by
    simpa only [Spec.preimage_comp, Spec.preimage_map] using congrArg Spec.preimage hr
  let c := (Spec.preimage w).hom
  change (Spec.preimage l).hom (reesChartRatio I t s) *
    (Spec.preimage r).hom (reesChartRatio I s t) = 1
  rw [← hL, ← hR, CommRingCat.comp_apply, CommRingCat.comp_apply, ← map_mul]
  exact (congrArg c (EPIPaperI.CobleSecondBlowupChart.cobleSecondNativeOverlap_ratios_mul I t s)).trans
    (map_one c)

end EPI.ActualReesAffineSpecReciprocal
