import EPIPaperISexticOriginalCobleDVRPlaneAwayCut
import BiranIISurjectiveKernelSquare

/-! The original ambient old plane is the actual closed coefficient fibre
of the relative plane. Component Marked Rees geometry and subsequent
two-open glue are deliberately not part of this statement. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomogeneousLocalization
open BiranII.SurjectiveKernelSquare
open EPIPaperI.ActualPlaneChartZero (grade Poly₃)
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]
local notation "Dvr" => PowerSeries K
local notation "HomPoly" => MvPolynomial (Fin 3) Dvr
local notation "G" => originalCobleDVRPlaneGrading K
local notation "H" => EPIPaperI.ActualPlaneChartZero.grade K
local notation "F" => originalCobleDVRPlaneGradedCut K
local notation "ρ" => (PowerSeries.constantCoeff : Dvr →+* K)

def originalCobleOldPlaneAwayCoeff (s₀ : Poly₃ K) : K →+* Away H s₀ :=
  @algebraMap K (Away H s₀) _ _
    (HomogeneousLocalization.algebra (R := K) (A := Poly₃ K) (ι := ℕ) H (Submonoid.powers s₀))

private theorem planeScalarCut_ker :
    RingHom.ker ρ = Ideal.span (Set.singleton (PowerSeries.X : Dvr)) := by
  apply Ideal.ext
  intro x
  rw [RingHom.mem_ker]
  have hm : x ∈ Ideal.span (Set.singleton (PowerSeries.X : Dvr)) ↔ PowerSeries.X ∣ x :=
    (Ideal.mem_span_singleton : x ∈ Ideal.span ({(PowerSeries.X : Dvr)} : Set Dvr) ↔ PowerSeries.X ∣ x)
  exact (PowerSeries.X_dvd_iff (φ := x)).symm.trans hm.symm

private theorem nativePlaneAway_coeff_square {s : HomPoly} {d : ℕ} (hs : s ∈ G d) :
    (Away.map F s).comp (originalCobleDVRPlaneAwayCoeff K s) =
      (originalCobleOldPlaneAwayCoeff K (F s)).comp ρ := by
  apply RingHom.ext
  intro x
  change Away.map F s (originalCobleDVRPlaneAwayCoeff K s x) =
    originalCobleOldPlaneAwayCoeff K (F s) (ρ x)
  have hs₀ : F s ∈ H d := (F).map_mem hs
  have hC : F (algebraMap Dvr HomPoly x) = algebraMap K (Poly₃ K) (ρ x) :=
    MvPolynomial.map_C ρ x
  have hleft : Away.mk G hs 0 (algebraMap Dvr HomPoly x)
      (by simpa only [zero_nsmul] using SetLike.algebraMap_mem_graded G x) =
        originalCobleDVRPlaneAwayCoeff K s x :=
    Away.mk_zero_eq_algebraMap (R := Dvr) (𝒜 := G) hs x
  have hright : Away.mk H hs₀ 0 (algebraMap K (Poly₃ K) (ρ x))
      (by simpa only [zero_nsmul] using SetLike.algebraMap_mem_graded H (ρ x)) =
        originalCobleOldPlaneAwayCoeff K (F s) (ρ x) :=
    Away.mk_zero_eq_algebraMap (R := K) (𝒜 := H) hs₀ (ρ x)
  rw [← hleft, ← hright, Away.map_mk]
  apply val_injective (Submonoid.powers (F s))
  rw [Away.val_mk, Away.val_mk, hC]

theorem originalCobleDVRPlaneCut_chart_cartesian {s : HomPoly} {d : ℕ} (hs : s ∈ G d) :
    IsPullback (Spec.map (CommRingCat.ofHom (Away.map F s)))
      (Spec.map (CommRingCat.ofHom (originalCobleOldPlaneAwayCoeff K (F s))))
      (Spec.map (CommRingCat.ofHom (originalCobleDVRPlaneAwayCoeff K s)))
      (Spec.map (CommRingCat.ofHom ρ)) := by
  have hk : (RingHom.ker ρ).map (originalCobleDVRPlaneAwayCoeff K s) =
      RingHom.ker (Away.map F s) := by
    rw [planeScalarCut_ker K, originalCobleDVRPlaneAwayCut_kernel K hs, Ideal.map_span]
    have hS :
        (originalCobleDVRPlaneAwayCoeff K s) '' Set.singleton (PowerSeries.X : Dvr) =
          Set.singleton (originalCobleDVRPlaneAwayCoeff K s (PowerSeries.X : Dvr)) :=
      Set.image_singleton
    exact congrArg (fun T : Set (Away G s) => Ideal.span T) hS
  have hF : Function.Surjective F :=
    MvPolynomial.map_surjective (σ := Fin 3) ρ PowerSeries.constantCoeff_surj
  exact isPullback_SpecMap_of_isPushout _ _ _ _
    (isPushout_of_surjective_ker_map (originalCobleDVRPlaneAwayCoeff K s) ρ (Away.map F s)
      (originalCobleOldPlaneAwayCoeff K (F s)) PowerSeries.constantCoeff_surj
      (Away.map_surjective hF hs) (nativePlaneAway_coeff_square K hs) hk)

theorem originalCobleDVRPlaneCut_cartesian :
    IsPullback (originalCobleDVRPlaneCut K)
      (Proj.toSpecCoeff (R := K) H) (Proj.toSpecCoeff (R := Dvr) G)
      (Spec.map (CommRingCat.ofHom ρ)) := by
  let p : Proj H ⟶ Proj G := originalCobleDVRPlaneCut K
  let π : Proj G ⟶ Spec (CommRingCat.of Dvr) := Proj.toSpecCoeff (R := Dvr) G
  let π₀ : Proj H ⟶ Spec (CommRingCat.of K) := Proj.toSpecCoeff (R := K) H
  let k : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of Dvr) := Spec.map (CommRingCat.ofHom ρ)
  let C : (Proj G).OpenCover := (Proj.affineOpenCover G).openCover
  have hIr : HomogeneousIdeal.irrelevant H ≤ (HomogeneousIdeal.irrelevant G).map F :=
    HomogeneousIdeal.irrelevant_le_map_of_surjective F
      (MvPolynomial.map_surjective (σ := Fin 3) ρ PowerSeries.constantCoeff_surj)
  change IsPullback p π₀ π k
  refine Scheme.isPullback_of_openCover p π₀ π k C ?_
  rintro ⟨⟨d, hd⟩, ⟨s, hs⟩⟩
  let Xs : Scheme := Spec (CommRingCat.of (Away G s))
  let Xs₀ : Scheme := Spec (CommRingCat.of (Away H (F s)))
  let j : Xs ⟶ Proj G := Proj.awayι G s hs hd
  let j₀ : Xs₀ ⟶ Proj H := Proj.awayι H (F s) ((F).map_mem hs) hd
  let f : Xs₀ ⟶ Xs := Spec.map (CommRingCat.ofHom (Away.map F s))
  let eG : (Proj.basicOpen G s).toScheme ≅ Xs := Proj.basicOpenIsoSpec G s hs hd
  let eH : (Proj.basicOpen H (F s)).toScheme ≅ Xs₀ :=
    Proj.basicOpenIsoSpec H (F s) ((F).map_mem hs) hd
  have hj : eG.inv ≫ (Proj.basicOpen G s).ι = j := Proj.basicOpenIsoSpec_inv_ι G s hs hd
  have hj₀ : eH.inv ≫ (Proj.basicOpen H (F s)).ι = j₀ :=
    Proj.basicOpenIsoSpec_inv_ι H (F s) ((F).map_mem hs) hd
  let _ : IsIso eG.inv := eG.isIso_inv
  let _ : IsIso eH.inv := eH.isIso_inv
  let _ : IsOpenImmersion j :=
    Eq.mp (congrArg (fun z : Xs ⟶ Proj G => IsOpenImmersion z) hj)
      (IsOpenImmersion.comp eG.inv (Proj.basicOpen G s).ι)
  let _ : IsOpenImmersion j₀ :=
    Eq.mp (congrArg (fun z : Xs₀ ⟶ Proj H => IsOpenImmersion z) hj₀)
      (IsOpenImmersion.comp eH.inv (Proj.basicOpen H (F s)).ι)
  have hComm : j₀ ≫ p = f ≫ j := Proj.awayι_comp_map F hIr hd s hs
  have hRange : p ⁻¹ᵁ j.opensRange = j₀.opensRange :=
    (congrArg (fun U : (Proj G).Opens => p ⁻¹ᵁ U) (Proj.opensRange_awayι G s hs hd)).trans
      ((Proj.map_preimage_basicOpen F hIr s).trans
        (Proj.opensRange_awayι H (F s) ((F).map_mem hs) hd).symm)
  have hOpen : IsPullback f j₀ j p := IsOpenImmersion.isPullback f j₀ j p hComm hRange
  let e : Xs₀ ≅ pullback p j := hOpen.flip.isoPullback
  have he₁ : e.hom ≫ pullback.snd p j = f := hOpen.flip.isoPullback_hom_snd
  have he₂ : e.hom ≫ pullback.fst p j = j₀ := hOpen.flip.isoPullback_hom_fst
  have hC : j ≫ π = Spec.map (CommRingCat.ofHom (originalCobleDVRPlaneAwayCoeff K s)) :=
    Proj.awayι_toSpecCoeff (R := Dvr) G hs hd
  have hC₀ : j₀ ≫ π₀ =
      Spec.map (CommRingCat.ofHom (originalCobleOldPlaneAwayCoeff K (F s))) :=
    Proj.awayι_toSpecCoeff (R := K) H ((F).map_mem hs) hd
  have hAffine : IsPullback f (j₀ ≫ π₀) (j ≫ π) k := by
    rw [hC, hC₀]
    exact originalCobleDVRPlaneCut_chart_cartesian K hs
  change IsPullback (pullback.snd p j) (pullback.fst p j ≫ π₀) (j ≫ π) k
  refine hAffine.of_iso e (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · exact (Category.comp_id f).trans he₁.symm
  · rw [Iso.refl_hom, Category.comp_id, ← Category.assoc, he₂]
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]

end EPIPaperISexticProj.E0AlgebraicSpecialization
