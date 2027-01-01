import EPIPaperISexticOriginalCobleDVRCanonicalNativeGammaUnitOpenCartesian

/-! The unit cut is a literal affine open of the constructed first
family. The localization kernel is the actual second-center ideal
on that open, not just an ideal in a presentation of its support. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII EPIOneMarkedRees HomogeneousLocalization
open EPIPaperI.CriticalActualRelativeTenMarkCenter (center Plane)
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev J := center (originalCobleDVRMarkedArc K v)
private abbrev J₀ := OriginalCobleOldCoordinateCenter K
private abbrev ρ := MvPolynomial.map (σ := Fin 2) (PowerSeries.constantCoeff (R := K))
private abbrev d (t : actualReesIndex (J K v)) :=
  originalCobleDVRSelectedReesDenominator K v t (1 : Plane K)
private abbrev B (t : actualReesIndex (J K v)) := Away (reesAlgebra.grade (J K v)) (d K v t)
private abbrev j (t : actualReesIndex (J K v)) :=
  recoveredCobleDVRNativeSelectedChart K v (d K v t)
    (originalCobleDVRSelectedReesDenominator_degree K v t (1 : Plane K))
private abbrev l (t : actualReesIndex (J K v)) (f : B K v t) :=
  Spec.map (CommRingCat.ofHom (algebraMap (B K v t) (Localization.Away f)))
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev I := originalCobleDVRSecondCenter K v

abbrev originalCobleDVRCanonicalNativeGammaUnitOpenArrow
    (t : actualReesIndex (J K v)) (f : B K v t) := l K v t f ≫ j K v t

private theorem actualUnitOpen_isOpenImmersion (t : actualReesIndex (J K v)) (f : B K v t) :
    IsOpenImmersion (originalCobleDVRCanonicalNativeGammaUnitOpenArrow K v t f) := by
  let _ : IsOpenImmersion (l K v t f) :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of (B K v t)) f
  let _ : IsOpenImmersion (j K v t) := recoveredCobleDVRNativeSelectedChart_openImmersion K v (d K v t)
    (originalCobleDVRSelectedReesDenominator_degree K v t (1 : Plane K))
  change IsOpenImmersion (l K v t f ≫ j K v t)
  infer_instance

attribute [local instance] actualUnitOpen_isOpenImmersion

abbrev originalCobleDVRCanonicalNativeGammaUnitAffineOpen
    (t : actualReesIndex (J K v)) (f : B K v t) : (Y K v).affineOpens :=
  let k := originalCobleDVRCanonicalNativeGammaUnitOpenArrow K v t f
  ⟨k ''ᵁ ⊤, (isAffineOpen_top _).image_of_isOpenImmersion k⟩

abbrev originalCobleDVRCanonicalNativeGammaUnitSections
    (t : actualReesIndex (J K v)) (f : B K v t) :
    CommRingCat.of (Localization.Away f) ≅
      Γ(Y K v,(originalCobleDVRCanonicalNativeGammaUnitAffineOpen K v t f).val) :=
  (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away f))).symm ≪≫
    ((originalCobleDVRCanonicalNativeGammaUnitOpenArrow K v t f).appIso ⊤).symm

theorem originalCobleDVRCanonicalNativeGammaUnitOpen_center_exact
    (s : actualReesIndex (J₀ K)) (t : actualReesIndex (J K v)) (ht : (ρ K) t.val=s.val)
    (hn : originalCobleAffineNormalizationFromPlane K s.val ≠ 0)
    (hp : (J₀ K).map (originalCobleAffineNormalizationFromPlane K) =
      Ideal.span (Set.singleton (originalCobleAffineNormalizationFromPlane K s.val)))
    (f : B K v t) (hf : IsUnit (originalCobleDVRCanonicalNativeGammaCoeff K v s t ht hn hp f)) :
    let q := originalCobleDVRCanonicalNativeGammaCoeff K v s t ht hn hp
    let z := IsLocalization.Away.lift (S := Localization.Away f) (g := q) f hf
    (I K v).ideal (originalCobleDVRCanonicalNativeGammaUnitAffineOpen K v t f) =
      z.ker.map (originalCobleDVRCanonicalNativeGammaUnitSections K v t f).hom.hom := by
  let q := originalCobleDVRCanonicalNativeGammaCoeff K v s t ht hn hp
  let z := IsLocalization.Away.lift (S := Localization.Away f) (g := q) f hf
  let zz := CommRingCat.ofHom z
  let S := CommRingCat.of (Localization.Away f)
  let X := Spec S
  let T : X.affineOpens := ⟨⊤,isAffineOpen_top X⟩
  let k := originalCobleDVRCanonicalNativeGammaUnitOpenArrow K v t f
  let e := k.appIso (⊤ : X.Opens)
  let p := originalCobleDVRSecondCenterInclusion K v
  let i := originalCobleGammaConormalAChart K
  let V := originalCobleDVRCanonicalNativeGammaUnitAffineOpen K v t f
  let _ : IsClosedImmersion p := originalCobleDVRSecondCenter_isClosedImmersion K v
  have hP : p.ker = I K v := rfl
  have hPB : IsPullback (Spec.map zz) i k p :=
    originalCobleDVRCanonicalNativeGamma_after_unit_open_cartesian K v s t ht hn hp f hf
  have hI : ((I K v).comap k).ideal T = z.ker.map (Scheme.ΓSpecIso S).inv.hom :=
    (congrArg (fun J : (Y K v).IdealSheafData => (J.comap k).ideal T) hP).symm.trans
      ((Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion p.ker k T).trans
        ((Scheme.ker_ideal_of_isPullback_of_isOpenImmersion p (Spec.map zz) i k hPB T).symm.trans
          (Scheme.Hom.ker_Spec_map_ideal_top zz)))
  have hc : ((I K v).ideal V).comap e.inv.hom = z.ker.map (Scheme.ΓSpecIso S).inv.hom :=
    (Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion (I K v) k T).symm.trans hI
  have hs : Function.Surjective e.inv.hom := (ConcreteCategory.bijective_of_isIso e.inv).surjective
  calc
    _ = (((I K v).ideal V).comap e.inv.hom).map e.inv.hom :=
      (Ideal.map_comap_of_surjective e.inv.hom hs _).symm
    _ = (z.ker.map (Scheme.ΓSpecIso S).inv.hom).map e.inv.hom :=
      congrArg (Ideal.map e.inv.hom) hc
    _ = _ := Ideal.map_map (Scheme.ΓSpecIso S).inv.hom e.inv.hom

end EPIPaperISexticProj.E0AlgebraicSpecialization
