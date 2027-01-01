import EPIActualPrincipalGenericFibre
import EPI.SeamProperSmooth
import Mathlib.AlgebraicGeometry.Morphisms.SmoothFiber
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap

/-! An affine smooth relative-curve neighbourhood of a prescribed non-node
mark on an actual split central fibre. The two field-valued fibres are the
literal constant and fraction morphisms of the same original power-series
trait. The special-fibre smoothness is proved by its schematic union, not
supplied as a smooth-locus hypothesis. -/
namespace EPI.NativeSmoothTraitHorizontalSection
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.Incidence.Coble.ProjCoordinates (space ground)
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

private theorem smooth_residue_of_literal_field_fibre
    {X S : Scheme.{u}} (f : X ⟶ S) (L : Type u) [Field L]
    (c : Spec (.of L) ⟶ S) (x : Spec (.of L))
    [Smooth (pullback.snd f c)] :
    Smooth (f.fiberToSpecResidueField (c x)) := by
  let d := Spec.map (c.residueFieldMap x)
  have hflat : Flat d := by
    change Flat (Spec.map (c.residueFieldMap x))
    apply Flat.SpecMap_iff.mpr
    let _ : Algebra (S.residueField (c x)) ((Spec (.of L)).residueField x) :=
      (c.residueFieldMap x).hom.toAlgebra
    change (algebraMap (S.residueField (c x)) ((Spec (.of L)).residueField x)).Flat
    exact RingHom.flat_algebraMap_iff.mpr inferInstance
  have hsurj : Surjective d :=
    ⟨fun y => ⟨IsLocalRing.closedPoint _, Subsingleton.elim _ y⟩⟩
  have hqc : QuasiCompact d := by
    change QuasiCompact (Spec.map (c.residueFieldMap x))
    infer_instance
  have hC := isPullback_fiberToSpecResidueField_of_isPullback
    (IsPullback.of_hasPullback f c) x
  have hS : Smooth ((pullback.snd f c).fiberToSpecResidueField x) := by
    change Smooth (pullback.snd (pullback.snd f c) ((Spec (.of L)).fromSpecResidueField x))
    infer_instance
  exact MorphismProperty.of_isPullback_of_descendsAlong
    (P := @Smooth) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    hC.flip ⟨⟨hsurj,hflat⟩,hqc⟩ hS

private theorem smooth_from_actual_two_trait_fibres
    (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of (PowerSeries k))) [Flat f] [LocallyOfFinitePresentation f]
    (h0 : Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom
      (PowerSeries.constantCoeff (R := k))))))
    (hη : Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom
      (algebraMap (PowerSeries k) (FractionRing (PowerSeries k))))))) : Smooth f := by
  let c := Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R := k)))
  let η := Spec.map (CommRingCat.ofHom
    (algebraMap (PowerSeries k) (FractionRing (PowerSeries k))))
  have : IsLocalization.Away (PowerSeries.X : PowerSeries k) (FractionRing (PowerSeries k)) :=
    EPI.ActualPrincipalGenericFibre.powerSeries_fractionRing_isAway_X k
  have hCover (z : Spec (.of (PowerSeries k))) : z ∈ Set.range c ∨ z ∈ Set.range η := by
    by_cases hz : PowerSeries.X ∈ z.asIdeal
    · left
      change z ∈ Set.range (PrimeSpectrum.comap (PowerSeries.constantCoeff (R:=k)))
      rw [_root_.range_comap_of_surjective k _ PowerSeries.constantCoeff_surj,
        PowerSeries.ker_coeff_eq_max_ideal,PowerSeries.maximalIdeal_eq_span_X]
      exact (PrimeSpectrum.mem_zeroLocus _ _).mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hz))
    · right
      change z ∈ Set.range (PrimeSpectrum.comap (algebraMap (PowerSeries k) (FractionRing (PowerSeries k))))
      rw [PrimeSpectrum.localization_away_comap_range (FractionRing (PowerSeries k)) PowerSeries.X]
      exact hz
  have : Smooth (pullback.snd f c) := h0
  have : Smooth (pullback.snd f η) := hη
  apply Smooth.of_smooth_fiberToSpecResidueField f
  intro z
  rcases hCover z with ⟨x,rfl⟩ | ⟨x,rfl⟩
  · exact smooth_residue_of_literal_field_fibre f k c x
  · exact smooth_residue_of_literal_field_fibre f (FractionRing (PowerSeries k)) η x

private theorem smooth_on_actual_off_union
    (k : Type u) [Field k] {Y : Scheme.{u}} (r : Y ⟶ Spec (.of k))
    (I J : Y.IdealSheafData) (hUnion : I ⊓ J = ⊥)
    (E : I.subscheme ≅ space k 1)
    (hGround : E.inv ≫ I.subschemeι ≫ r = ground k 1)
    (V : Y.Opens) (hOff : V ≤ J.support.compl) :
    SmoothOfRelativeDimension 1 (V.ι ≫ r) := by
  have hJ : J.comap V.ι = ⊤ :=
    (comap_eq_top_iff J V.ι).mpr (top_unique (fun x _ => hOff x.property))
  have hI : I.comap V.ι = ⊥ := by
    have h := congrArg (fun D : Y.IdealSheafData => D.comap V.ι) hUnion
    change (I ⊓ J).comap V.ι = (⊥ : Y.IdealSheafData).comap V.ι at h
    rw [comap_inf_of_isOpenImmersion I J V.ι,hJ,inf_top_eq,comap_bot] at h
    exact h
  let g : V.toScheme ⟶ I.subscheme := IsClosedImmersion.lift I.subschemeι V.ι
    (I.ker_subschemeι.le.trans ((I.le_ker_iff_comap_eq_bot V.ι).mpr hI))
  have hg : g ≫ I.subschemeι = V.ι := IsClosedImmersion.lift_fac _ _ _
  have hPB : IsPullback g (𝟙 V.toScheme) I.subschemeι V.ι :=
    IsPullback.of_vert_isIso_mono ⟨hg.trans (Category.id_comp _).symm⟩
  have : IsOpenImmersion g :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hPB.flip inferInstance
  have : SmoothOfRelativeDimension 1 (ground k 1) :=
    EPI.Incidence.Coble.ProperBridge.smooth_space k 1
  have hw : g ≫ E.hom ≫ ground k 1 = V.ι ≫ r := by
    calc
      _ = g ≫ I.subschemeι ≫ r := by
        rw [← hGround]
        simp only [E.hom_inv_id_assoc]
      _ = _ := by rw [← Category.assoc,hg]
  rw [← hw]
  exact inferInstanceAs (SmoothOfRelativeDimension (0 + (0 + 1))
    (g ≫ E.hom ≫ ground k 1))

theorem actual_native_smooth_affine_near_off_union_mark
    (k : Type u) [Field k] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (.of (PowerSeries k))) [Flat p] [LocallyOfFinitePresentation p]
    (a0 : Y ⟶ X) (r0 : Y ⟶ Spec (.of k))
    (H0 : IsPullback a0 r0 p (Spec.map (CommRingCat.ofHom
      (PowerSeries.constantCoeff (R := k)))))
    (I J : Y.IdealSheafData) (hUnion : I ⊓ J = ⊥)
    (E : I.subscheme ≅ space k 1)
    (hGround : E.inv ≫ I.subschemeι ≫ r0 = ground k 1)
    (q : Spec (.of k) ⟶ I.subscheme)
    (hOff : I.subschemeι (q (IsLocalRing.closedPoint k)) ∈ J.support.compl)
    (hη : Smooth (pullback.snd p (Spec.map (CommRingCat.ofHom
      (algebraMap (PowerSeries k) (FractionRing (PowerSeries k))))))) :
    ∃ U : X.affineOpens,
      a0 (I.subschemeι (q (IsLocalRing.closedPoint k))) ∈ U.val ∧
      SmoothOfRelativeDimension 1 (U.val.ι ≫ p) ∧
      a0 ⁻¹ᵁ U.val ≤ J.support.compl := by
  let c := Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R := k)))
  let η := Spec.map (CommRingCat.ofHom
    (algebraMap (PowerSeries k) (FractionRing (PowerSeries k))))
  have hc : IsClosedImmersion c := IsClosedImmersion.spec_of_surjective _
    PowerSeries.constantCoeff_surj
  have : IsClosedImmersion a0 :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) H0.flip hc
  let y : Y := I.subschemeι (q (IsLocalRing.closedPoint k))
  obtain ⟨S,hS,hPre⟩ := a0.isClosedEmbedding.isEmbedding.isInducing.isOpen_iff.mp
    J.support.compl.isOpen
  let W : X.Opens := ⟨S,hS⟩
  have hW0 : a0 ⁻¹ᵁ W = J.support.compl := TopologicalSpace.Opens.ext hPre
  have hyW : a0 y ∈ W := by
    change y ∈ a0 ⁻¹ᵁ W
    rw [hW0]
    exact hOff
  let f := W.ι ≫ p
  have : Flat f := by
    change Flat (W.ι ≫ p)
    infer_instance
  have : LocallyOfFinitePresentation f := by
    change LocallyOfFinitePresentation (W.ι ≫ p)
    infer_instance
  let V0 := a0 ⁻¹ᵁ W
  have hP0 : IsPullback (a0 ∣_ W) (V0.ι ≫ r0) f c :=
    (isPullback_morphismRestrict a0 W).paste_vert H0
  have hV0 : SmoothOfRelativeDimension 1 (V0.ι ≫ r0) :=
    smooth_on_actual_off_union k r0 I J hUnion E hGround V0 (le_of_eq hW0)
  have : Smooth (V0.ι ≫ r0) := SmoothOfRelativeDimension.smooth 1 _
  have hs0 : Smooth (pullback.snd f c) := by
    rw [← hP0.isoPullback_inv_snd]
    infer_instance
  let bη := pullback.fst p η
  let rη := pullback.snd p η
  have : Smooth rη := hη
  let Vη := bη ⁻¹ᵁ W
  have hPη : IsPullback (bη ∣_ W) (Vη.ι ≫ rη) f η :=
    (isPullback_morphismRestrict bη W).paste_vert (IsPullback.of_hasPullback p η)
  have hsη : Smooth (pullback.snd f η) := by
    rw [← hPη.isoPullback_inv_snd]
    infer_instance
  have : Smooth f := smooth_from_actual_two_trait_fibres k f hs0 hsη
  obtain ⟨d,B,hB,V,hV,hx,e,hStd⟩ :=
    f.exists_isStandardSmoothOfRelativeDimension_of_smooth ⟨a0 y,hyW⟩
  have : SmoothOfRelativeDimension d (Spec.map (f.appLE B V e)) := by
    rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension d)]
    exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ hStd
  have : SmoothOfRelativeDimension d (hV.fromSpec ≫ f) := by
    rw [← IsAffineOpen.SpecMap_appLE_fromSpec f hB hV e]
    exact inferInstanceAs (SmoothOfRelativeDimension (d + 0) _)
  have hDim : SmoothOfRelativeDimension d (V.ι ≫ f) := by
    have h := (inferInstance : SmoothOfRelativeDimension (0 + d)
      (hV.isoSpec.hom ≫ hV.fromSpec ≫ f))
    rwa [Nat.zero_add,← Category.assoc,hV.isoSpec_hom_fromSpec] at h
  let U : X.Opens := W.ι ''ᵁ V
  have hUa : IsAffineOpen U := hV.image_of_isOpenImmersion W.ι
  have hUy : a0 y ∈ U := ⟨⟨a0 y,hyW⟩, hx, rfl⟩
  have hUW : U ≤ W := by
    change W.ι ''ᵁ V ≤ W
    simpa only [Scheme.Opens.opensRange_ι] using W.ι.image_le_opensRange V
  have hOffU : a0 ⁻¹ᵁ U ≤ J.support.compl := by
    calc
      _ ≤ a0 ⁻¹ᵁ W := a0.preimage_mono hUW
      _ = _ := hW0
  have hUdim : SmoothOfRelativeDimension d (U.ι ≫ p) := by
    have hh : U.ι ≫ p = (W.ι.isoImage V).inv ≫ V.ι ≫ f := by
      change U.ι ≫ p = (W.ι.isoImage V).inv ≫ V.ι ≫ W.ι ≫ p
      calc
        U.ι ≫ p = ((W.ι.isoImage V).inv ≫ V.ι ≫ W.ι) ≫ p :=
          congrArg (fun g : U.toScheme ⟶ X => g ≫ p)
            (W.ι.isoImage_inv_ι V).symm
        _ = _ := by simp only [Category.assoc]
    rw [hh]
    let _ : SmoothOfRelativeDimension 0 (W.ι.isoImage V).inv := inferInstance
    let _ : SmoothOfRelativeDimension d (V.ι ≫ f) := hDim
    have hcomp : SmoothOfRelativeDimension (0 + d)
        ((W.ι.isoImage V).inv ≫ (V.ι ≫ f)) :=
      AlgebraicGeometry.smoothOfRelativeDimension_comp
        (n := 0) (m := d) (f := (W.ι.isoImage V).inv) (V.ι ≫ f)
    simpa only [Nat.zero_add] using hcomp
  let C := a0 ⁻¹ᵁ U
  have hC : IsPullback (a0 ∣_ U) (C.ι ≫ r0) (U.ι ≫ p) c :=
    (isPullback_morphismRestrict a0 U).paste_vert H0
  have hdimd : SmoothOfRelativeDimension d (C.ι ≫ r0) :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension d) hC hUdim
  have hdim1 : SmoothOfRelativeDimension 1 (C.ι ≫ r0) :=
    smooth_on_actual_off_union k r0 I J hUnion E hGround C hOffU
  have : Nonempty C.toScheme := ⟨⟨y,hUy⟩⟩
  have hd := TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
    (C.ι ≫ r0) (n := d)
  have hOne := TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
    (C.ι ≫ r0) (n := 1)
  have hd1 : d = 1 := by exact_mod_cast hd.symm.trans hOne
  exact ⟨⟨U,hUa⟩,hUy,hd1 ▸ hUdim,hOffU⟩

end
end EPI.NativeSmoothTraitHorizontalSection
