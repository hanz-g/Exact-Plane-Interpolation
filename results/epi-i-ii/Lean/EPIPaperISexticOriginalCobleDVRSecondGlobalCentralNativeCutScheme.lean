import EPIPaperISexticOriginalCobleDVRSecondGlobalCentralNativeChart

/-! The honest coefficient cut of each original ambient degree-one
chart is Spec of its native quotient, as a square into the global
central fibre. This keeps both the affine immersion and the same
global closed coefficient cut. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open scoped AlgebraicGeometry
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev F := originalCobleDVRFirstGlued K v
private abbrev J (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev B (U : (F K v).affineOpens) (t : actualReesIndex (J K v U)) :=
  actualReesChart (J K v U) t

abbrev originalCobleDVRSecondGlobalDegreeOneTauIdeal (U : (F K v).affineOpens)
    (t : actualReesIndex (J K v U)) : Ideal (B K v U t) :=
  Ideal.span (Set.singleton
    (originalCobleDVRSecondGlobalDegreeOneCoeff K v U t (PowerSeries.X : PowerSeries K)))

abbrev OriginalCobleDVRSecondGlobalDegreeOneCentralRing (U : (F K v).affineOpens)
    (t : actualReesIndex (J K v U)) :=
  B K v U t ⧸ originalCobleDVRSecondGlobalDegreeOneTauIdeal K v U t

abbrev originalCobleDVRSecondGlobalDegreeOneCentralNativeInclusion (U : (F K v).affineOpens)
    (t : actualReesIndex (J K v U)) :
    Spec (CommRingCat.of (OriginalCobleDVRSecondGlobalDegreeOneCentralRing K v U t)) ⟶
      Spec (CommRingCat.of (B K v U t)) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (originalCobleDVRSecondGlobalDegreeOneTauIdeal K v U t)))

private theorem centralImmersion : IsClosedImmersion (originalCobleDVRSecondCentralToGlobal K v) := by
  exact MorphismProperty.of_isPullback
    (originalCobleDVRSecondCentralOverOld_cartesian K v).flip
    (originalCobleDVROldToFirst_isClosedImmersion K v)

private theorem nativeCutImmersion (U : (F K v).affineOpens) (t : actualReesIndex (J K v U)) :
    IsClosedImmersion (originalCobleDVRSecondGlobalDegreeOneCentralNativeInclusion K v U t) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

private theorem centralNativeKernel (U : (F K v).affineOpens) (t : actualReesIndex (J K v U)) :
    (originalCobleDVRSecondGlobalDegreeOneCentralNativeInclusion K v U t).ker =
      (originalCobleDVRSecondCentralToGlobal K v).ker.comap
        (originalCobleDVRSecondGlobalDegreeOneArrow K v U t) := by
  let S := CommRingCat.of (B K v U t)
  let T := originalCobleDVRSecondGlobalDegreeOneTauIdeal K v U t
  let q : S ⟶ CommRingCat.of (S ⧸ T) := CommRingCat.ofHom (Ideal.Quotient.mk T)
  have hq : RingHom.ker q.hom = T := Ideal.mk_ker
  exact (Scheme.Hom.ker_Spec_map q).trans
    ((congrArg (fun L : Ideal S => Scheme.IdealSheafData.ofIdealTop
      (L.map (Scheme.ΓSpecIso S).inv.hom)) hq).trans
      (originalCobleDVRSecondGlobalCentral_ideal_on_degreeOne K v U t).symm)

def originalCobleDVRSecondGlobalDegreeOneCentralChart (U : (F K v).affineOpens)
    (t : actualReesIndex (J K v U)) :
    Spec (CommRingCat.of (OriginalCobleDVRSecondGlobalDegreeOneCentralRing K v U t)) ⟶
      OriginalCobleDVRSecondCentralFibre K v := by
  let c := originalCobleDVRSecondCentralToGlobal K v
  let a := originalCobleDVRSecondGlobalDegreeOneArrow K v U t
  let q := originalCobleDVRSecondGlobalDegreeOneCentralNativeInclusion K v U t
  let _ : IsClosedImmersion c := centralImmersion K v
  let _ : IsClosedImmersion q := nativeCutImmersion K v U t
  let p := pullback.fst a c
  let _ : IsClosedImmersion p := MorphismProperty.of_isPullback (IsPullback.of_hasPullback a c).flip
    (centralImmersion K v)
  have h : p.ker = q.ker :=
    (Scheme.IdealSheafData.ker_fst_of_isClosedImmersion c a).trans (centralNativeKernel K v U t).symm
  exact IsClosedImmersion.lift p q h.le ≫ pullback.snd a c

theorem originalCobleDVRSecondGlobalDegreeOneCentralChart_cartesian (U : (F K v).affineOpens)
    (t : actualReesIndex (J K v U)) :
    IsPullback (originalCobleDVRSecondGlobalDegreeOneCentralNativeInclusion K v U t)
      (originalCobleDVRSecondGlobalDegreeOneCentralChart K v U t)
      (originalCobleDVRSecondGlobalDegreeOneArrow K v U t)
      (originalCobleDVRSecondCentralToGlobal K v) := by
  let c := originalCobleDVRSecondCentralToGlobal K v
  let a := originalCobleDVRSecondGlobalDegreeOneArrow K v U t
  let q := originalCobleDVRSecondGlobalDegreeOneCentralNativeInclusion K v U t
  let _ : IsClosedImmersion c := centralImmersion K v
  let _ : IsClosedImmersion q := nativeCutImmersion K v U t
  let p := pullback.fst a c
  let _ : IsClosedImmersion p := MorphismProperty.of_isPullback (IsPullback.of_hasPullback a c).flip
    (centralImmersion K v)
  have h : p.ker = q.ker :=
    (Scheme.IdealSheafData.ker_fst_of_isClosedImmersion c a).trans (centralNativeKernel K v U t).symm
  let ℓ := IsClosedImmersion.lift p q h.le
  let _ : IsIso ℓ := IsClosedImmersion.isIso_lift p q h
  have h₀ : IsPullback q ℓ (𝟙 _) p := IsPullback.of_vert_isIso
    ⟨(Category.comp_id q).trans (IsClosedImmersion.lift_fac p q h.le).symm⟩
  change IsPullback q (ℓ ≫ pullback.snd a c) a c
  simpa only [Category.id_comp] using h₀.paste_vert (IsPullback.of_hasPullback a c)

end EPIPaperISexticProj.E0AlgebraicSpecialization
