import EPIPaperISexticOriginalCobleDVRCanonicalMovingRadiusAffine
import EPIPaperISexticOriginalCobleDVRReesAwayCoefficientCut

/-! The radius in the true first-family exceptional ideal is the
same coefficient t used in the whole-conductor native residual.
The sole denominator transport is the literal identity 1*t=t. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Opposite BiranII
open EPIPaperI.CriticalActualRelativeTenMarkCenter (center Plane)
open EPIOneMarkedRees EPIPaperI.CobleSecondBlowupChart HomogeneousLocalization
open scoped AlgebraicGeometry
attribute [local instance] originalCobleDVRSelectedFirstLeft_openImmersion
attribute [local instance] originalCobleDVRCanonicalMonomialChart_openImmersion
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev J := center (originalCobleDVRMarkedArc K v)
private abbrev T := reesAlgebra (J K v)
private abbrev G := reesAlgebra.grade (J K v)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev L := originalCobleDVRFirstMarkedExceptionalIdeal K v
private abbrev left := originalCobleDVRFirstLeft K v
private abbrev M (t : actualReesIndex (J K v)) := actualReesMonomial (J K v) t
private abbrev W (t : actualReesIndex (J K v)) := originalCobleDVRCanonicalMovingRadiusAffine K v t
private abbrev j (t : actualReesIndex (J K v)) := originalCobleDVRCanonicalMonomialChart K v t
private abbrev d (t : actualReesIndex (J K v)) := originalCobleDVRSelectedReesDenominator K v t 1
private abbrev U (t : actualReesIndex (J K v)) := originalCobleDVRSelectedGluedAffineOpen K v t 1
private abbrev E (t : actualReesIndex (J K v)) :=
  originalCobleDVRSelectedSectionsEquiv K v t 1 (U K v t) rfl

private def movingRadiusOneRingTransport (t : actualReesIndex (J K v)) (x : T K v)
    (h : x=M K v t) : Away (G K v) x ≃+* actualReesChart (J K v) t := by
  subst x
  exact RingEquiv.refl _

private theorem movingRadiusOneRingTransport_coeff (t : actualReesIndex (J K v)) (x : T K v)
    (h : x=M K v t) (p : Plane K) :
    movingRadiusOneRingTransport K v t x h (originalCobleDVRReesAwayCoeff K v x p) =
      algebraMap (Plane K) (actualReesChart (J K v) t) p := by
  subst x
  rfl

private theorem movingRadius_same_top_read (t : actualReesIndex (J K v))
    (x : T K v) (h : x=M K v t) (hx : x ∈ G K v 1)
    (V : (Y K v).affineOpens) (hV : V.val = left K v ''ᵁ Proj.basicOpen (G K v) x)
    (hW : V.val ≤ (W K v t).val) (z : Γ(Y K v,(W K v t).val)) :
    movingRadiusOneRingTransport K v t x h
      (recoveredCobleDVRNativeSelectedSectionsEquiv K v x hx V hV
        ((Y K v).presheaf.map (homOfLE hW).op z)) =
      (Scheme.ΓSpecIso (CommRingCat.of (actualReesChart (J K v) t))).hom
        (((j K v t).appIso ⊤).hom z) := by
  subst x
  let m := M K v t
  let a := j K v t
  let C := Spec (CommRingCat.of (actualReesChart (J K v) t))
  let e := Scheme.ΓSpecIso (CommRingCat.of (actualReesChart (J K v) t))
  have hV' : (⊤ : C.Opens) ≤ a ⁻¹ᵁ V.val :=
    recoveredCobleDVRNativeSelectedChart_top_le K v m hx V hV
  have hW' : (⊤ : C.Opens) ≤ a ⁻¹ᵁ (W K v t).val :=
    hV'.trans (a.preimage_mono hW)
  have hMap : (Y K v).presheaf.map (homOfLE hW).op ≫ a.appLE V.val ⊤ hV' =
      (a.appIso (⊤ : C.Opens)).hom :=
    (a.map_appLE hV' (homOfLE hW).op).trans (a.appIso_hom' (⊤ : C.Opens)).symm
  let r := (Y K v).presheaf.map (homOfLE hW).op
  change recoveredCobleDVRNativeSelectedSectionsEquiv K v m hx V hV (r z) =
    e.hom ((a.appIso (⊤ : C.Opens)).hom z)
  exact (recoveredCobleDVRNativeSelectedSections_apply K v m hx V hV (r z)).trans
    (congrArg e.hom (ConcreteCategory.congr_hom hMap z))

abbrev originalCobleDVRCanonicalSelectedRadius (t : actualReesIndex (J K v)) :
    Γ(Y K v,(U K v t).val) :=
  (E K v t).symm (originalCobleDVRReesAwayCoeff K v (d K v t) t.val)

theorem originalCobleDVRCanonicalSelectedRadius_matches (t : actualReesIndex (J K v)) :
    let hW : (U K v t).val ≤ (W K v t).val :=
      (originalCobleDVRCanonicalMovingRadiusAffine_selected_eq K v t).symm.le
    (Y K v).presheaf.map (homOfLE hW).op (originalCobleDVRCanonicalMovingRadiusSection K v t) =
      originalCobleDVRCanonicalSelectedRadius K v t := by
  let hW : (U K v t).val ≤ (W K v t).val :=
    (originalCobleDVRCanonicalMovingRadiusAffine_selected_eq K v t).symm.le
  let z := originalCobleDVRCanonicalMovingRadiusSection K v t
  let x := d K v t
  let b := E K v t
  have hm : x = M K v t := by
    change algebraMap (Plane K) (T K v) 1 * M K v t = M K v t
    rw [map_one,one_mul]
  let a := movingRadiusOneRingTransport K v t x hm
  let p := algebraMap (Plane K) (actualReesChart (J K v) t) t.val
  let e := Scheme.ΓSpecIso (CommRingCat.of (actualReesChart (J K v) t))
  have hZ : e.hom (((j K v t).appIso ⊤).hom z) = p :=
    (congrArg e.hom (((j K v t).appIso ⊤).inv_hom_id_apply _)).trans (e.inv_hom_id_apply p)
  have hRead := movingRadius_same_top_read K v t x hm
    (originalCobleDVRSelectedReesDenominator_degree K v t 1) (U K v t) rfl hW z
  let β := originalCobleDVRReesAwayCoeff K v x
  apply b.injective
  refine (a.injective (hRead.trans (hZ.trans ?_))).trans (b.apply_symm_apply (β t.val)).symm
  exact (movingRadiusOneRingTransport_coeff K v t x hm t.val).symm

theorem originalCobleDVRCanonicalSelectedRadius_generates (t : actualReesIndex (J K v)) :
    (L K v).ideal (U K v t) = Ideal.span (Set.singleton (originalCobleDVRCanonicalSelectedRadius K v t)) := by
  let hW := (originalCobleDVRCanonicalMovingRadiusAffine_selected_eq K v t).symm.le
  exact (originalCobleDVRCanonicalMovingRadius_generates_restrict K v t (U K v t) hW).trans
    (congrArg (fun z => Ideal.span (Set.singleton z)) (originalCobleDVRCanonicalSelectedRadius_matches K v t))

end EPIPaperISexticProj.E0AlgebraicSpecialization
