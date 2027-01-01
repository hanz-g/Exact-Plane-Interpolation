import EPIPaperISexticOriginalCobleDVRSecondWLocalEulerProjection

/-! Gluing exactly the actual original W refinements over the actual
normalization, and reading the output as an actual product square.
This is conditional only on the physical Euler transitions, not on
an independently chosen picture of W. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev G := OriginalCobleActualStrictTransform K
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K v
private abbrev p : W K v ⟶ G K := originalCobleDVRSecondGlobalWToGamma K v
private abbrev Q := standardBinaryProj K

def originalCobleDVRSecondEulerGammaToK : G K ⟶ Spec (CommRingCat.of K) :=
  originalCobleDVRSecondCenterInclusion K v ≫ originalCobleDVRFirstCoefficientProjection K v ≫
    Spec.map (CommRingCat.ofHom (PowerSeries.C : K →+* PowerSeries K))

private abbrev liftCover (C : (G K).OpenCover) := C.pullback₂ (p K v)

def originalCobleDVRSecondW_glueActualEulerProjection
    (C : (G K).OpenCover)
    (z : ∀ a : C.I₀, pullback (C.f a) (p K v) ⟶ Q K)
    (hz : ∀ a b : C.I₀,
      pullback.fst ((liftCover K v C).f a) ((liftCover K v C).f b) ≫ z a =
      pullback.snd ((liftCover K v C).f a) ((liftCover K v C).f b) ≫ z b) :
    W K v ⟶ Q K :=
  Scheme.Cover.glueMorphisms (liftCover K v C) z hz

theorem originalCobleDVRSecondW_glueActualEulerProjection_local
    (C : (G K).OpenCover)
    (z : ∀ a : C.I₀, pullback (C.f a) (p K v) ⟶ Q K)
    (hz : ∀ a b : C.I₀,
      pullback.fst ((liftCover K v C).f a) ((liftCover K v C).f b) ≫ z a =
      pullback.snd ((liftCover K v C).f a) ((liftCover K v C).f b) ≫ z b)
    (a : C.I₀) :
    pullback.snd (C.f a) (p K v) ≫ originalCobleDVRSecondW_glueActualEulerProjection K v C z hz = z a :=
  Scheme.Cover.ι_glueMorphisms (liftCover K v C) z hz a

theorem originalCobleDVRSecondW_glueActualEulerProjection_cartesian
    (C : (G K).OpenCover)
    (z : ∀ a : C.I₀, pullback (C.f a) (p K v) ⟶ Q K)
    (hz : ∀ a b : C.I₀,
      pullback.fst ((liftCover K v C).f a) ((liftCover K v C).f b) ≫ z a =
      pullback.snd ((liftCover K v C).f a) ((liftCover K v C).f b) ≫ z b)
    (h : ∀ a : C.I₀, IsPullback (pullback.fst (C.f a) (p K v)) (z a)
      (C.f a ≫ originalCobleDVRSecondEulerGammaToK K v) (standardBinaryProjection K)) :
    IsPullback (p K v) (originalCobleDVRSecondW_glueActualEulerProjection K v C z hz)
      (originalCobleDVRSecondEulerGammaToK K v) (standardBinaryProjection K) := by
  let p₀ := p K v
  let f := originalCobleDVRSecondW_glueActualEulerProjection K v C z hz
  let b := originalCobleDVRSecondEulerGammaToK K v
  refine Scheme.isPullback_of_openCover p₀ f b (standardBinaryProjection K) C ?_
  intro i
  change IsPullback (pullback.snd p₀ (C.f i)) (pullback.fst p₀ (C.f i) ≫ f)
    (C.f i ≫ b) (standardBinaryProjection K)
  let ι := pullbackSymmetry p₀ (C.f i)
  refine (h i).of_iso' ι (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · have hfst : ι.hom ≫ pullback.fst (C.f i) p₀ = pullback.snd p₀ (C.f i) :=
      pullbackSymmetry_hom_comp_fst p₀ (C.f i)
    exact hfst.trans (Category.comp_id _).symm
  · have hw := originalCobleDVRSecondW_glueActualEulerProjection_local K v C z hz i
    have hp : ι.hom ≫ pullback.snd (C.f i) p₀ = pullback.fst p₀ (C.f i) :=
      pullbackSymmetry_hom_comp_snd p₀ (C.f i)
    change ι.hom ≫ z i = (pullback.fst p₀ (C.f i) ≫ f) ≫ 𝟙 _
    exact (congrArg (fun g => ι.hom ≫ g) hw.symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (fun g => g ≫ f) hp).trans
        (Category.comp_id _).symm))
  · exact (Category.id_comp _).trans (Category.comp_id _).symm
  · exact (Category.id_comp _).trans (Category.comp_id _).symm

end EPIPaperISexticProj.E0AlgebraicSpecialization
