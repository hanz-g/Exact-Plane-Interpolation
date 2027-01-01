import EPIPaperICobleSecondNativeExceptionalFibre
import EPIPaperICobleSecondNativeExceptionalFrameBaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.IdealSheaf.Module

/-! One actual ideal power sheaf on the whole affine-base native Rees Proj.
Its exceptional subscheme is the original projection's schematic centre
fibre. On a native principal chart the image ideal is the exact power
already used in the quotient-tensor construction. -/
noncomputable section

namespace EPIPaperI.CobleSecondBlowupChart
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open scoped AlgebraicGeometry

universe u
variable {A : Type u} [CommRing A] (I : Ideal A)

abbrev nativeCentreIdealSheaf : (Spec (CommRingCat.of A)).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop
    (I.map (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom)

abbrev nativeExceptionalIdealSheaf : (Proj (reesAlgebra.grade I)).IdealSheafData :=
  (nativeExceptionalFibreToProj I).ker

abbrev nativeExceptionalPowerSheaf (n : ℕ) : (Proj (reesAlgebra.grade I)).Modules :=
  (nativeExceptionalIdealSheaf I ^ n).sheaf

/-- The whole exceptional ideal is the extension of the same base centre. -/
theorem nativeExceptionalIdealSheaf_eq_comap :
    nativeExceptionalIdealSheaf I = (nativeCentreIdealSheaf I).comap (reesProjToBaseSpec I) := by
  let q : CommRingCat.of A ⟶ CommRingCat.of (A ⧸ I) :=
    CommRingCat.ofHom (Ideal.Quotient.mk I)
  let _ : IsClosedImmersion (Spec.map q) :=
    IsClosedImmersion.spec_of_surjective q Ideal.Quotient.mk_surjective
  have hk : RingHom.ker q.hom = I := Ideal.mk_ker
  have hq : (Spec.map q).ker = nativeCentreIdealSheaf I :=
    (Scheme.Hom.ker_Spec_map q).trans
      (congrArg (fun J : Ideal A =>
        Scheme.IdealSheafData.ofIdealTop (J.map (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom)) hk)
  exact (Scheme.IdealSheafData.ker_fst_of_isClosedImmersion
    (Spec.map q) (reesProjToBaseSpec I)).trans
      (congrArg (fun J : (Spec (CommRingCat.of A)).IdealSheafData =>
        J.comap (reesProjToBaseSpec I)) hq)

/-- Along each genuine ambient chart, the power of this same ideal
is exactly the extension of the base ideal power in the native ring. -/
theorem nativeExceptionalIdealPowerSheaf_chart (t : actualReesIndex I) (n : ℕ) :
    (nativeExceptionalIdealSheaf I ^ n).comap (ambientNativeChartArrow I t) =
      Scheme.IdealSheafData.ofIdealTop
        ((nativeChartPowerIdeal I t n).map
          (Scheme.ΓSpecIso (CommRingCat.of (actualReesChart I t))).inv.hom) := by
  let B := actualReesChart I t
  let j : Spec (CommRingCat.of B) ⟶ Proj (reesAlgebra.grade I) := ambientNativeChartArrow I t
  let f : CommRingCat.of A ⟶ CommRingCat.of B := CommRingCat.ofHom (algebraMap A B)
  let σ := (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom
  let F := nativeCentreIdealSheaf I
  let D := nativeExceptionalIdealSheaf I
  let p := reesProjToBaseSpec I
  let ofTop (J : Ideal B) : (Spec (CommRingCat.of B)).IdealSheafData :=
    Scheme.IdealSheafData.ofIdealTop (J.map σ)
  have hD : D = F.comap p := nativeExceptionalIdealSheaf_eq_comap I
  have hj : j ≫ p = Spec.map f := reesActualChart_awayι_projToBaseSpec I t
  have hF : F.comap (Spec.map f) = ofTop (I.map f.hom) :=
    Scheme.IdealSheafData.comap_ofIdealTop_map_ΓSpecIso_inv f I
  have h : D.comap j = ofTop (I.map f.hom) :=
    (congrArg (fun J : (Proj (reesAlgebra.grade I)).IdealSheafData => J.comap j) hD).trans
      ((Scheme.IdealSheafData.comap_comp F j p).symm.trans
        ((congrArg (fun a : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A) =>
          F.comap a) hj).trans hF))
  have hP : nativeChartPowerIdeal I t n = (I.map f.hom) ^ n :=
    Ideal.map_pow f.hom I n
  have hTop : ofTop ((I.map f.hom) ^ n) = ofTop (I.map f.hom) ^ n :=
    (congrArg (fun Q => Scheme.IdealSheafData.ofIdealTop Q)
      (Ideal.map_pow σ (I.map f.hom) n)).trans
      (Scheme.IdealSheafData.ofIdealTop_pow ((I.map f.hom).map σ) n)
  calc
    (D ^ n).comap j = (D.comap j) ^ n := Scheme.IdealSheafData.comap_pow D j n
    _ = ofTop (I.map f.hom) ^ n := congrArg (fun J => J ^ n) h
    _ = ofTop ((I.map f.hom) ^ n) := hTop.symm
    _ = ofTop (nativeChartPowerIdeal I t n) := congrArg ofTop hP.symm

end EPIPaperI.CobleSecondBlowupChart
