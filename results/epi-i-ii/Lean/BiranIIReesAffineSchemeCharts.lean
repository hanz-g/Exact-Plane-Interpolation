import BiranIIActualReesProjection
import BiranIIReesActualAffineMapMatch
import BiranIIReesProjChartMap

/-! Actual affine blow-up charts: prove composition facts on opaque
generic rings, then use explicitly typed coordinate maps on the same chart. -/
namespace BiranII
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
noncomputable section
universe u

private theorem specOfHom_comp {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : S →+* T) :
    Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom f) =
      Spec.map (CommRingCat.ofHom (g.comp f)) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

private theorem specOfHom_comp_assoc_plain {R S T : Type u}
    [CommRing R] [CommRing S] [CommRing T] {Z : Scheme.{u}}
    (f : R →+* S) (g : S →+* T) (k : Spec (.of R) ⟶ Z) :
    Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom f) ≫ k =
      Spec.map (CommRingCat.ofHom (g.comp f)) ≫ k :=
  (Category.assoc _ _ _).symm.trans (congrArg (fun l => l ≫ k) (specOfHom_comp f g))

private theorem specArrowToBase {R W D : Type u}
    [CommRing R] [CommRing W] [CommRing D] {Z : Scheme.{u}}
    (m : Spec (.of D) ⟶ Z) (j : Spec (.of W) ⟶ Z)
    (p : Z ⟶ Spec (.of R)) (e : W →+* D) (f : R →+* W) (c : R →+* D)
    (hm : m = Spec.map (CommRingCat.ofHom e) ≫ j)
    (hj : j ≫ p = Spec.map (CommRingCat.ofHom f))
    (hc : e.comp f = c) :
    m ≫ p = Spec.map (CommRingCat.ofHom c) := by
  rw [hm, Category.assoc, hj, specOfHom_comp f e, hc]


variable {A : Type u} [CommRing A] (I : Ideal A) {a : A} (ha : a ∈ I)

private def reesAffineBlowupCoordIso :
    CommRingCat.of (Away (ReesG I) (reesAlgebra.monomialDegreeOne ha)) ≅
      CommRingCat.of (affineChartRing I a) :=
  (reesAlgebra.awayEquivAffineBlowup (Localization.Away a) ha).toRingEquiv.toCommRingCatIso

private def reesAffineBlowupChartSpecIso :
    Spec (.of (affineChartRing I a)) ≅
      Spec (.of (Away (ReesG I) (reesAlgebra.monomialDegreeOne ha))) :=
  Scheme.Spec.mapIso (reesAffineBlowupCoordIso I ha).op

private def reesAffineBlowupRawChartMap :
    Spec (.of (Away (ReesG I) (reesAlgebra.monomialDegreeOne ha))) ⟶ Proj (ReesG I) :=
  Proj.awayι (ReesG I) (reesAlgebra.monomialDegreeOne ha)
    (reesAlgebra.monomialDegreeOne_mem_grade ha) (by decide : 0 < 1)

private theorem reesAffineBlowupRawChartMap_isOpenImmersion :
    IsOpenImmersion (reesAffineBlowupRawChartMap I ha) := by
  unfold reesAffineBlowupRawChartMap
  infer_instance

def reesAffineBlowupOpenArrow : Spec (.of (affineChartRing I a)) ⟶ Proj (ReesG I) :=
  (reesAffineBlowupChartSpecIso I ha).hom ≫ reesAffineBlowupRawChartMap I ha

private theorem reesAffineBlowupOpenArrow_eq_spec :
    reesAffineBlowupOpenArrow I ha =
      Spec.map (CommRingCat.ofHom
        (reesAlgebra.awayEquivAffineBlowup (Localization.Away a) ha).toRingEquiv.toRingHom) ≫
      Proj.awayι (ReesG I) (reesAlgebra.monomialDegreeOne ha)
        (reesAlgebra.monomialDegreeOne_mem_grade ha) (by decide : 0 < 1) :=
  rfl

instance reesAffineBlowupOpenArrow_isOpenImmersion :
    IsOpenImmersion (reesAffineBlowupOpenArrow I ha) := by
  let _ : IsOpenImmersion (reesAffineBlowupRawChartMap I ha) :=
    reesAffineBlowupRawChartMap_isOpenImmersion I ha
  unfold reesAffineBlowupOpenArrow
  exact IsOpenImmersion.comp (reesAffineBlowupChartSpecIso I ha).hom
    (reesAffineBlowupRawChartMap I ha)

theorem reesAffineBlowupOpenArrow_opensRange :
    (reesAffineBlowupOpenArrow I ha).opensRange =
      Proj.basicOpen (ReesG I) (reesAlgebra.monomialDegreeOne ha) := by
  let _ : IsOpenImmersion (reesAffineBlowupRawChartMap I ha) :=
    reesAffineBlowupRawChartMap_isOpenImmersion I ha
  have h := Scheme.Hom.opensRange_comp_of_isIso (reesAffineBlowupChartSpecIso I ha).hom
    (reesAffineBlowupRawChartMap I ha)
  exact h.trans (Proj.opensRange_awayι (ReesG I) (reesAlgebra.monomialDegreeOne ha)
    (reesAlgebra.monomialDegreeOne_mem_grade ha) (by decide : 0 < 1))


theorem reesAffineBlowupOpenArrow_base (ha0 : a ≠ 0) :
    reesAffineBlowupOpenArrow I ha ≫ reesProjToBaseSpec I =
      Spec.map (CommRingCat.ofHom (algebraMap A (affineChartRing I a))) := by
  let t : actualReesIndex I := ⟨a, ha, ha0⟩
  let W := actualReesChart I t
  let D := affineChartRing I a
  let e : W ≃ₐ[A] D := reesActualChartToAffineBlowup I t
  let f : A →+* W := algebraMap A W
  let j : Spec (.of W) ⟶ Proj (ReesG I) :=
    Proj.awayι (ReesG I) (actualReesMonomial I t)
      (reesAlgebra.monomialDegreeOne_mem_grade t.property.1) (by decide : 0 < 1)
  have hm : reesAffineBlowupOpenArrow I ha =
      Spec.map (CommRingCat.ofHom e.toRingEquiv.toRingHom) ≫ j :=
    reesAffineBlowupOpenArrow_eq_spec I ha
  have hj : j ≫ reesProjToBaseSpec I = Spec.map (CommRingCat.ofHom f) :=
    reesActualChart_awayι_projToBaseSpec I t
  have hc : e.toRingEquiv.toRingHom.comp f = algebraMap A D :=
    RingHom.ext (AlgEquiv.commutes (R := A) (A₁ := W) (A₂ := D) e)
  exact specArrowToBase (reesAffineBlowupOpenArrow I ha) j (reesProjToBaseSpec I)
    e.toRingEquiv.toRingHom f (algebraMap A D) hm hj hc

variable [IsDomain A] (s : A) (ha0 : a ≠ 0) (hs0 : s ≠ 0)

theorem reesAffineBlowupOpenArrow_change :
    reesAffineBlowupOpenArrow (affineChartChangeIdeal I s)
      (Ideal.mem_map_of_mem (algebraMap A (Localization.Away s)) ha) ≫
      reesCoefficientProjMap I (algebraMap A (Localization.Away s)) =
    Spec.map (CommRingCat.ofHom (affineChartChange_oldToTarget I a s ha ha0 hs0).toRingHom) ≫
      reesAffineBlowupOpenArrow I ha := by
  let L := Localization.Away s
  let f : A →+* L := algebraMap A L
  let J := affineChartChangeIdeal I s
  let aL := f a
  have haL : aL ∈ J := Ideal.mem_map_of_mem f ha
  let W := Away (ReesG I) (reesAlgebra.monomialDegreeOne ha)
  let WL := Away (ReesG J) (reesAlgebra.monomialDegreeOne haL)
  let C := affineChartRing I a
  let D := affineChartChangeTarget I a s
  let e : W →+* C :=
    (reesAlgebra.awayEquivAffineBlowup (Localization.Away a) ha).toRingEquiv.toRingHom
  let eL : WL →+* D :=
    (reesAlgebra.awayEquivAffineBlowup (Localization.Away aL) haL).toRingEquiv.toRingHom
  let o : C →+* D := (affineChartChange_oldToTarget I a s ha ha0 hs0).toRingHom
  let m : W →+* WL := reesCoefficientActualAwayMap I f ha
  let p : Proj (ReesG J) ⟶ Proj (ReesG I) := reesCoefficientProjMap I f
  let j : Spec (.of W) ⟶ Proj (ReesG I) :=
    Proj.awayι (ReesG I) (reesAlgebra.monomialDegreeOne ha)
      (reesAlgebra.monomialDegreeOne_mem_grade ha) (by decide : 0 < 1)
  let jL : Spec (.of WL) ⟶ Proj (ReesG J) :=
    Proj.awayι (ReesG J) (reesAlgebra.monomialDegreeOne haL)
      (reesAlgebra.monomialDegreeOne_mem_grade haL) (by decide : 0 < 1)
  have hm : jL ≫ p = Spec.map (CommRingCat.ofHom m) ≫ j :=
    reesCoefficientProjMap_awayι I f ha
  have hr : eL.comp m = o.comp e :=
    RingHom.ext (reesCoefficientActualAwayMap_matchesAffineChange I a s ha ha0 hs0)
  calc
    _ = Spec.map (CommRingCat.ofHom eL) ≫ (jL ≫ p) :=
      (congrArg (fun l => l ≫ p) (reesAffineBlowupOpenArrow_eq_spec J haL)).trans
        (Category.assoc _ _ _)
    _ = Spec.map (CommRingCat.ofHom eL) ≫ Spec.map (CommRingCat.ofHom m) ≫ j :=
      congrArg (fun h => Spec.map (CommRingCat.ofHom eL) ≫ h) hm
    _ = Spec.map (CommRingCat.ofHom (eL.comp m)) ≫ j := specOfHom_comp_assoc_plain m eL j
    _ = Spec.map (CommRingCat.ofHom (o.comp e)) ≫ j :=
      congrArg (fun h : W →+* D => Spec.map (CommRingCat.ofHom h) ≫ j) hr
    _ = Spec.map (CommRingCat.ofHom o) ≫ Spec.map (CommRingCat.ofHom e) ≫ j :=
      (specOfHom_comp_assoc_plain e o j).symm
    _ = _ := congrArg (fun l => Spec.map (CommRingCat.ofHom o) ≫ l)
      (reesAffineBlowupOpenArrow_eq_spec I ha).symm

end
end BiranII
