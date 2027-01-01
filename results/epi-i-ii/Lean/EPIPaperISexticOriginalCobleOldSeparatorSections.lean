import EPIPaperISexticOriginalCobleReesStrictTransformLocalization

/-! The actual basic open of the old Rees chart corresponding to the
same separator, and its canonical localized section-ring readback.
The restriction arrow is the old scheme presheaf map, not a new chart. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open AlgebraicGeometry CategoryTheory Opposite BiranII
open EPIPaperI.ActualPlaneChartZero
open scoped AlgebraicGeometry

universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
variable (t : actualReesIndex (OriginalCobleOldCoordinateCenter K)) (s : Poly₂ K)

private abbrev Y := OriginalCobleGluedOldArm K
private abbrev U := originalCobleOldReesAffineOpen K t
private abbrev B := OriginalCobleOldReesChartRing K t
private abbrev L := Localization.Away (algebraMap (Poly₂ K) (B K t) s)

def originalCobleOldSeparatorBaseEquiv :
    Γ(Y K,(U K t).val) ≃+* B K t := by
  let e := originalCobleOldReesBaseSections K t
  let _ : IsIso e := originalCobleOldReesBaseSections_isIso K t
  exact (asIso e).commRingCatIsoToRingEquiv

theorem originalCobleOldSeparatorBaseEquiv_hom :
    (originalCobleOldSeparatorBaseEquiv K t).toRingHom =
      (originalCobleOldReesBaseSections K t).hom := rfl

def originalCobleOldSeparatorSection :
    Γ(Y K,(U K t).val) :=
  (originalCobleOldSeparatorBaseEquiv K t).symm (algebraMap (Poly₂ K) (B K t) s)

abbrev originalCobleOldSeparatorAffineOpen : (Y K).affineOpens :=
  (Y K).affineBasicOpen (originalCobleOldSeparatorSection K t s)

private theorem oldSeparator_le :
    (originalCobleOldSeparatorAffineOpen K t s).val ≤ (U K t).val :=
  (Y K).basicOpen_le (originalCobleOldSeparatorSection K t s)

def originalCobleOldSeparatorRestriction :
    Γ(Y K,(U K t).val) →+* Γ(Y K,(originalCobleOldSeparatorAffineOpen K t s).val) :=
  ((Y K).presheaf.map (homOfLE (oldSeparator_le K t s)).op).hom

private theorem originalCobleOldSeparatorPowers :
    (Submonoid.powers (originalCobleOldSeparatorSection K t s)).map
        (originalCobleOldSeparatorBaseEquiv K t).toMonoidHom =
      Submonoid.powers (algebraMap (Poly₂ K) (B K t) s) :=
  (Submonoid.map_powers _ _).trans
    (congrArg Submonoid.powers
      ((originalCobleOldSeparatorBaseEquiv K t).apply_symm_apply
        (algebraMap (Poly₂ K) (B K t) s)))

def originalCobleOldSeparatorSectionsEquiv :
    Γ(Y K,(originalCobleOldSeparatorAffineOpen K t s).val) ≃+* L K t s := by
  let c := originalCobleOldSeparatorSection K t s
  let _ : Algebra Γ(Y K,(U K t).val)
      Γ(Y K,(originalCobleOldSeparatorAffineOpen K t s).val) :=
    Scheme.algebra_section_section_basicOpen (X := Y K) (U := (U K t).val) c
  let _ : IsLocalization.Away c Γ(Y K,(originalCobleOldSeparatorAffineOpen K t s).val) :=
    (U K t).property.isLocalization_basicOpen c
  exact IsLocalization.ringEquivOfRingEquiv
    Γ(Y K,(originalCobleOldSeparatorAffineOpen K t s).val) (L K t s)
    (originalCobleOldSeparatorBaseEquiv K t) (originalCobleOldSeparatorPowers K t s)

theorem originalCobleOldSeparatorSections_restriction (x : Γ(Y K,(U K t).val)) :
    originalCobleOldSeparatorSectionsEquiv K t s
      (originalCobleOldSeparatorRestriction K t s x) =
      algebraMap (B K t) (L K t s) ((originalCobleOldReesBaseSections K t).hom x) := by
  let c := originalCobleOldSeparatorSection K t s
  let _ : Algebra Γ(Y K,(U K t).val)
      Γ(Y K,(originalCobleOldSeparatorAffineOpen K t s).val) :=
    Scheme.algebra_section_section_basicOpen (X := Y K) (U := (U K t).val) c
  let _ : IsLocalization.Away c Γ(Y K,(originalCobleOldSeparatorAffineOpen K t s).val) :=
    (U K t).property.isLocalization_basicOpen c
  change originalCobleOldSeparatorSectionsEquiv K t s
      (algebraMap Γ(Y K,(U K t).val)
        Γ(Y K,(originalCobleOldSeparatorAffineOpen K t s).val) x) =
    algebraMap (B K t) (L K t s) (originalCobleOldSeparatorBaseEquiv K t x)
  exact IsLocalization.ringEquivOfRingEquiv_eq (originalCobleOldSeparatorPowers K t s) x

/-- Both maps on the right are the original old-chart section map and
its actual separator localization. Applies in particular to the genuine Γ ideal. -/
theorem originalCobleOldSeparatorIdeal_readback (J : (Y K).IdealSheafData) :
    (J.ideal (originalCobleOldSeparatorAffineOpen K t s)).map
        (originalCobleOldSeparatorSectionsEquiv K t s).toRingHom =
      ((J.ideal (U K t)).map (originalCobleOldReesBaseSections K t).hom).map
        (algebraMap (B K t) (L K t s)) := by
  let V := originalCobleOldSeparatorAffineOpen K t s
  let e := originalCobleOldSeparatorSectionsEquiv K t s
  let ρ := originalCobleOldSeparatorRestriction K t s
  let α : B K t →+* L K t s := algebraMap _ _
  let β : Γ(Y K,(U K t).val) →+* B K t := (originalCobleOldReesBaseSections K t).hom
  have h₁ : (J.ideal (U K t)).map ρ = J.ideal V := J.map_ideal (oldSeparator_le K t s)
  have h₂ : e.toRingHom.comp ρ = α.comp β :=
    RingHom.ext (originalCobleOldSeparatorSections_restriction K t s)
  change (J.ideal V).map e.toRingHom = ((J.ideal (U K t)).map β).map α
  rw [← h₁, Ideal.map_map, h₂]
  exact (Ideal.map_map (I := J.ideal (U K t)) β α).symm

end EPIPaperISexticProj.E0AlgebraicSpecialization
