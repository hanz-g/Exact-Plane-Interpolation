import EPIPaperISexticOriginalADenseOpenAlgebra
import Mathlib.AlgebraicGeometry.OpenImmersion

/-! The actual principal-open scheme used for the original A chart.
The same Spec of the localized source ring maps to both actual affine
charts. This module proves its affine square, not global birationality. -/
noncomputable section

namespace EPIPaperISexticProj
open AlgebraicGeometry CategoryTheory
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]
variable (d : AffineImageRing K)

abbrev literalOriginalADenseOpenScheme : Scheme.{u} :=
  Spec (CommRingCat.of (Localization.Away (actualImageFactorRing K d)))

def literalOriginalADenseSourceChart :
    literalOriginalADenseOpenScheme K d ⟶ Spec (CommRingCat.of (SrcA K)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (SrcA K)
    (Localization.Away (actualImageFactorRing K d))))

def literalOriginalADenseImageChart :
    literalOriginalADenseOpenScheme K d ⟶ Spec (CommRingCat.of (AffineImageRing K)) :=
  Spec.map (CommRingCat.ofHom (Localization.awayMap (actualImageFactorRing K) d)) ≫
    Spec.map (CommRingCat.ofHom (algebraMap (AffineImageRing K) (Localization.Away d)))

private theorem actualAwayMap_comp {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (d : R) :
    (Localization.awayMap f d).comp (algebraMap R (Localization.Away d)) =
      (algebraMap S (Localization.Away (f d))).comp f := by
  unfold Localization.awayMap IsLocalization.Away.map
  exact IsLocalization.map_comp _

theorem literalOriginalADenseAffine_square :
    literalOriginalADenseSourceChart K d ≫
      Spec.map (CommRingCat.ofHom (actualImageFactorRing K)) =
        literalOriginalADenseImageChart K d := by
  let A := CommRingCat.of (AffineImageRing K)
  let B := CommRingCat.of (SrcA K)
  let A' := CommRingCat.of (Localization.Away d)
  let B' := CommRingCat.of (Localization.Away (actualImageFactorRing K d))
  let f : A ⟶ B := CommRingCat.ofHom (actualImageFactorRing K)
  let a : A ⟶ A' := CommRingCat.ofHom (algebraMap (AffineImageRing K) (Localization.Away d))
  let b : B ⟶ B' := CommRingCat.ofHom (algebraMap (SrcA K)
    (Localization.Away (actualImageFactorRing K d)))
  let l : A' ⟶ B' := CommRingCat.ofHom (Localization.awayMap (actualImageFactorRing K) d)
  have hring : a ≫ l = f ≫ b :=
    congrArg (fun g : AffineImageRing K →+* Localization.Away (actualImageFactorRing K d) =>
      CommRingCat.ofHom g) (actualAwayMap_comp (actualImageFactorRing K) d)
  have hspec : Spec.map (f ≫ b) = Spec.map (a ≫ l) :=
    congrArg (fun g : A ⟶ B' => Spec.map g) hring.symm
  change Spec.map b ≫ Spec.map f = Spec.map l ≫ Spec.map a
  exact (Spec.map_comp f b).symm.trans (hspec.trans (Spec.map_comp a l))

instance literalOriginalADenseSourceChart_isOpenImmersion :
    IsOpenImmersion (literalOriginalADenseSourceChart K d) :=
  Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of (SrcA K))
    (actualImageFactorRing K d)

theorem literalOriginalADenseSourceChart_opensRange :
    (literalOriginalADenseSourceChart K d).opensRange =
      PrimeSpectrum.basicOpen (actualImageFactorRing K d) :=
  Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of (SrcA K)) (actualImageFactorRing K d)

private theorem specMapIso_of_actual_bijective {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Bijective f) :
    IsIso (Spec.map (CommRingCat.ofHom f)) := by
  let e : Spec (CommRingCat.of S) ≅ Spec (CommRingCat.of R) :=
    Scheme.Spec.mapIso (RingEquiv.ofBijective f hf).toCommRingCatIso.op
  change IsIso e.hom
  infer_instance

theorem literalOriginalADenseImageChart_isOpenImmersion
    (hd : Function.Bijective (Localization.awayMap (actualImageFactorRing K) d)) :
    IsOpenImmersion (literalOriginalADenseImageChart K d) := by
  let lRing : CommRingCat.of (Localization.Away d) ⟶
      CommRingCat.of (Localization.Away (actualImageFactorRing K d)) :=
    CommRingCat.ofHom (Localization.awayMap (actualImageFactorRing K) d)
  let l : literalOriginalADenseOpenScheme K d ⟶ Spec (CommRingCat.of (Localization.Away d)) :=
    Spec.map lRing
  let a := Spec.map (CommRingCat.ofHom (algebraMap (AffineImageRing K) (Localization.Away d)))
  let _ : IsIso l := specMapIso_of_actual_bijective (R := Localization.Away d)
    (S := Localization.Away (actualImageFactorRing K d))
    (Localization.awayMap (actualImageFactorRing K) d) hd
  let _ : IsOpenImmersion l := inferInstance
  let _ : IsOpenImmersion a :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of (AffineImageRing K)) d
  change IsOpenImmersion (l ≫ a)
  infer_instance

end EPIPaperISexticProj
