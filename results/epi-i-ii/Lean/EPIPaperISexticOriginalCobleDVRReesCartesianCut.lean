import EPIPaperISexticOriginalCobleDVRReesAwayCut
import EPIPaperISexticOriginalCobleDVRMarkedProjCut
import BiranIISurjectiveKernelSquare

/-! The actual old left Coble Rees arm is the closed coefficient base
change of the genuine first relative affine Rees arm, on those same
scheme arrows. This does not compare the global glued projective blowups. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperI.CriticalActualRelativeTenMarkCenter EPIOneMarkedRees
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization
open BiranII.SurjectiveKernelSquare
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

local notation "L" => Plane K
local notation "L₀" => MvPolynomial (Fin 2) K
local notation "J" => center (originalCobleDVRMarkedArc K v)
local notation "J₀" => OriginalCobleOldCoordinateCenter K
local notation "T" => reesAlgebra J
local notation "T₀" => reesAlgebra J₀
local notation "G" => reesAlgebra.grade J
local notation "G₀" => reesAlgebra.grade J₀
local notation "F" => originalCobleDVRMarkedReesGradedCut K v
local notation "aC" => originalCobleDVRReesAwayCoeff K v
local notation "aC₀" => originalCobleOldReesAwayCoeff K
local notation "ρ" => MvPolynomial.map (σ := Fin 2) (PowerSeries.constantCoeff (R := K))

private theorem originalCobleDVRReesChart_coeff_cut (s : T) {d : ℕ} (hs : s ∈ G d) :
    (Away.map F s).comp (aC s) = (aC₀ (F s)).comp ρ := by
  apply RingHom.ext
  intro a
  change Away.map F s (aC s a) = aC₀ (F s) (ρ a)
  have hs₀ : F s ∈ G₀ d := (F).map_mem hs
  have hC : F (algebraMap L T a) = algebraMap L₀ T₀ (ρ a) :=
    originalCobleDVRMarkedReesGradedCut_scalar K v a
  have hleft : Away.mk G hs 0 (algebraMap L T a)
      (by simpa only [zero_nsmul] using SetLike.algebraMap_mem_graded G a) = aC s a :=
    Away.mk_zero_eq_algebraMap (R := L) (𝒜 := G) hs a
  have hright : Away.mk G₀ hs₀ 0 (algebraMap L₀ T₀ (ρ a))
      (by simpa only [zero_nsmul] using SetLike.algebraMap_mem_graded G₀ (ρ a)) = aC₀ (F s) (ρ a) :=
    Away.mk_zero_eq_algebraMap (R := L₀) (𝒜 := G₀) hs₀ (ρ a)
  rw [← hleft, ← hright, Away.map_mk]
  apply val_injective (Submonoid.powers (F s))
  rw [Away.val_mk, Away.val_mk, hC]

theorem originalCobleDVRReesChart_cut_cartesian (s : T) {d : ℕ} (hs : s ∈ G d) :
    IsPullback (Spec.map (CommRingCat.ofHom (Away.map F s)))
      (Spec.map (CommRingCat.ofHom (aC₀ (F s))))
      (Spec.map (CommRingCat.ofHom (aC s))) (Spec.map (CommRingCat.ofHom ρ)) := by
  have hk : (RingHom.ker ρ).map (aC s) = RingHom.ker (Away.map F s) := by
    rw [originalCobleDVRReesAffineCut_kernel K, originalCobleDVRReesAwayCut_kernel K v hs,
      Ideal.map_span, Set.image_singleton]
  have hρ : Function.Surjective ρ := MvPolynomial.map_surjective (σ := Fin 2)
    (PowerSeries.constantCoeff : PowerSeries K →+* K) PowerSeries.constantCoeff_surj
  have hF : Function.Surjective F := originalCobleDVRMarkedReesCut_surjective K v
  have hs' : Function.Surjective (Away.map F s) :=
    HomogeneousLocalization.Away.map_surjective hF hs
  exact isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_of_surjective_ker_map
    (aC s) ρ (Away.map F s) (aC₀ (F s)) hρ hs'
    (originalCobleDVRReesChart_coeff_cut K v s hs) hk)

theorem originalCobleDVRMarkedProjCut_closed_base_cartesian :
    IsPullback (originalCobleDVRMarkedProjCut K v)
      (BiranII.reesProjToBaseSpec J₀) (BiranII.reesProjToBaseSpec J)
      (Spec.map (CommRingCat.ofHom ρ)) := by
  rw [EPIPaperISexticProj.E0AlgebraicSpecialization.reesProjToCoeff J₀, EPIPaperISexticProj.E0AlgebraicSpecialization.reesProjToCoeff J]
  let p : Proj G₀ ⟶ Proj G := originalCobleDVRMarkedProjCut K v
  let π : Proj G ⟶ Spec (CommRingCat.of L) := Proj.toSpecCoeff (R := L) G
  let π₀ : Proj G₀ ⟶ Spec (CommRingCat.of L₀) := Proj.toSpecCoeff (R := L₀) G₀
  let k : Spec (CommRingCat.of L₀) ⟶ Spec (CommRingCat.of L) := Spec.map (CommRingCat.ofHom ρ)
  let C : (Proj G).OpenCover := (Proj.affineOpenCover G).openCover
  change IsPullback p π₀ π k
  refine Scheme.isPullback_of_openCover p π₀ π k C ?_
  rintro ⟨⟨d, hd⟩, ⟨s, hs⟩⟩
  let Xs : Scheme := Spec (CommRingCat.of (Away G s))
  let Xs₀ : Scheme := Spec (CommRingCat.of (Away G₀ (F s)))
  let j : Xs ⟶ Proj G := Proj.awayι G s hs hd
  let j₀ : Xs₀ ⟶ Proj G₀ := Proj.awayι G₀ (F s) ((F).map_mem hs) hd
  let f : Xs₀ ⟶ Xs := Spec.map (CommRingCat.ofHom (Away.map F s))
  have hOpen : IsPullback f j₀ j p := originalCobleDVRMarkedProjCut_open_square K v s hs hd
  let e : Xs₀ ≅ pullback p j := hOpen.flip.isoPullback
  have he₁ : e.hom ≫ pullback.snd p j = f := hOpen.flip.isoPullback_hom_snd
  have he₂ : e.hom ≫ pullback.fst p j = j₀ := hOpen.flip.isoPullback_hom_fst
  have hC : j ≫ π = Spec.map (CommRingCat.ofHom (aC s)) := Proj.awayι_toSpecCoeff G hs hd
  have hC₀ : j₀ ≫ π₀ = Spec.map (CommRingCat.ofHom (aC₀ (F s))) :=
    Proj.awayι_toSpecCoeff G₀ ((F).map_mem hs) hd
  have hAffine : IsPullback f (j₀ ≫ π₀) (j ≫ π) k := by
    rw [hC, hC₀]
    exact originalCobleDVRReesChart_cut_cartesian K v s hs
  change IsPullback (pullback.snd p j) (pullback.fst p j ≫ π₀) (j ≫ π) k
  refine hAffine.of_iso e (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · exact (Category.comp_id f).trans he₁.symm
  · rw [Iso.refl_hom, Category.comp_id, ← Category.assoc, he₂]
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]

end EPIPaperISexticProj.E0AlgebraicSpecialization
