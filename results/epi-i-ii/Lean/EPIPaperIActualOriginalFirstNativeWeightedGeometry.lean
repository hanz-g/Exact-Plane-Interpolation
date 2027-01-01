import EPIPaperIActualOriginalFirstNativeWeightedIdealDirectImage
import BiranIINativeOldWeightedReesPushforwardExact
import BiranIINativeOpenExceptionalTwist
import BiranIINativeWeightedLineDirectImage
import BiranIIOriginalLabelledPlaneNativeQuotientLift
import BiranIINativeWeightedSelectedGeometryCertificate
import BiranIIOriginalTauFirstPlaneLabels
import BiranIINativeCofinalSiteTensorFrame
import EPIActualNativeFrameTransport
import BiranIINativeStandardProjectivePlaneIntegral
import EPIPaperICriticalProjectiveX0WeightFrame

/-! The marked geometry certificate on the literal original first blowup,
with the original coordinate ordering, the exact native weighted tensor,
and every short exact row starting with that same line. This does not
introduce an auxiliary selected blowup or assume exact direct image. -/
namespace EPI.Incidence.Coble.FirstNormalNativeWeight
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace MvPolynomial reesAlgebra
open AlgebraicGeometry.Scheme.Modules Scheme.IdealSheafData
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.Copies
open BiranII.OriginalTauFirstPlaneLabels BiranII.OriginalLabelledPlaneNativeQuotientLift
open BiranII.NativeOldWeightedReesPushforwardExact BiranII.NativeOpenExceptionalTwist
open BiranII.OriginalFirstNativeExceptionalIdealSheaf BiranII.NativeWeightedLineDirectImage
open BiranII.NativeWeightedSelectedGeometryCertificate BiranII.NativeCofinalSiteTensorFrame
open BiranII.NativeStandardProjectivePlaneIntegral
open EPI.ActualNativeFrameTransport EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIOneMarkedRees
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u

theorem actual_original_first_native_tau_plane_mark_readback
    (K : Type u) [Field K] (v : K × K) :
    (tauFirstPlaneIso K).inv ≫ Proj.toSpecCoeff (R := K)
      (homogeneousSubmodule (Option (Fin 2)) K) = ProjectiveMarks.base K ∧
      markedPoint (markCoordinate v) ≫ ((tauFirstPlaneIso K).inv ≫ (tauFirstPlaneIso K).hom) =
        Spec.map (CommRingCat.ofHom (MvPolynomial.eval (markCoordinate v))) ≫ xZeroParameterization K := by
  let e := tauFirstPlaneIso K
  let g := Proj.toSpecCoeff (R := K) (homogeneousSubmodule (Fin 3) K)
  refine ⟨?_,?_⟩
  · calc
      e.inv ≫ Proj.toSpecCoeff (R := K) (homogeneousSubmodule (Option (Fin 2)) K) =
          e.inv ≫ (e.hom ≫ g) :=
        congrArg (fun f => e.inv ≫ f) (tau_first_plane_iso_over_ground K).symm
      _ = g := e.inv_hom_id_assoc g
  · calc
      markedPoint (markCoordinate v) ≫ (e.inv ≫ e.hom) = markedPoint (markCoordinate v) :=
        (congrArg (fun f => markedPoint (markCoordinate v) ≫ f) e.inv_hom_id).trans
          (Category.comp_id _)
      _ = _ := rfl

theorem actual_original_first_native_weighted_geometry
    (K : Type u) [Field K] (W : Ten → Fin 2 → K) (d : Separated W)
    (degree : ℕ) (m : Ten → ℕ) :
    let Q := (Scheme.Modules.pullback (tauFirstPlaneIso K).inv).obj
      (Proj.twistingSheaf (homogeneousSubmodule (Option (Fin 2)) K) (degree : ℤ))
    let H := ExceptionalWeight.weight W m
    let M := siteTensor ((Scheme.Modules.pullback (down W)).obj Q) H.sheaf
    NativeWeightedSelectedGeometry (family W) (ProjectiveMarks.base K) (down W) M Q
      (originalFirstBaseWeight W m) (Finset.univ : Finset Ten)
      (fun i => (markedPoint (W i)).ker) m := by
  intro Q H M
  let p := down W
  let K₀ := originalFirstBaseWeight W m
  let _ : IsIntegral (Surface W) := actual_original_native_first_integral W d
  let _ : IsIntegral (Plane K) :=
    actual_native_coordinate_projective_space_integral (k := K) (0 : Fin 3)
  let w := (tauFirstPlaneIso K).inv
  let GP := homogeneousSubmodule (Option (Fin 2)) K
  let xs : Option (Fin 2) → MvPolynomial (Option (Fin 2)) K := MvPolynomial.X
  have hx₀ (a : Option (Fin 2)) : xs a ∈ GP 1 := MvPolynomial.X_mem_homogeneousSubmodule a
  have hCov₀ : (⨆ a, Proj.basicOpen GP (xs a)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top GP xs (MvPolynomial.irrelevant_eq_span_X (Option (Fin 2)) K).le
  have hQ : HasNativeCofinalFrames Q :=
    pullback_hasNativeCofinalFrames w _ (proj_hasNativeCofinalFrames xs hx₀ hCov₀ (degree : ℤ))
  have hCart : H.IsEffectiveCartier := ExceptionalWeight.cartier d m
  have hHframe : HasNativeCofinalFrames H.sheaf := by
    apply ideal_hasNativeCofinalFrames H
    intro z
    obtain ⟨V,hV,a,ha,hId⟩ := hCart z
    exact ⟨V,hV,a,(Commute.isRegular_iff (fun r => mul_comm a r)).mpr ha,hId⟩
  have hM : HasNativeCofinalFrames M :=
    actual_site_tensor_has_native_cofinal_frames _ _
      (pullback_hasNativeCofinalFrames p Q hQ) hHframe
  let L := chooseAll d
  let A (i : Ten) := CommRingCat.of (LocalRing (L i))
  let J (i : Ten) : Ideal (A i) := radialIdeal (L i)
  let x (i : Ten) : Fin 2 → A i := originalNativeRadialPivots (L i)
  let u (i : Ten) : Spec (A i) ⟶ Plane K := around (L i)
  let l (i : Ten) : Proj (grade (J i)) ⟶ Surface W := upstairs d (L i)
  let _ : ∀ i, IsOpenImmersion (u i) := fun i => inferInstanceAs (IsOpenImmersion (around (L i)))
  let _ : ∀ i, IsOpenImmersion (l i) := fun i => inferInstanceAs (IsOpenImmersion (upstairs d (L i)))
  have hOff : IsPullback (𝟙 (outside W).toScheme) (plain W) (outside W).ι p :=
    actual_original_native_first_off_cartesian W
  have HC (i : Ten) : IsPullback (Proj.toSpecCoeff (grade (J i))) (l i) (u i) p :=
    upstairs_square d (L i)
  have hCov : outside W ⊔ (⨆ i, (u i).opensRange) = ⊤ :=
    actual_original_native_first_all_window_cover W d L
  have hx (i : Ten) (a : Fin 2) : x i a ∈ J i :=
    (actual_original_native_radial_window_regular_pair (L i)).1 a
  have hxJ (i : Ten) : Ideal.span (Set.range (x i)) = J i :=
    (actual_original_native_radial_window_regular_pair (L i)).2.1
  have hJ (i : Ten) : Ideal.span ({x i 0,x i 1} : Set (A i)) = J i :=
    (actual_original_native_radial_window_regular_pair (L i)).2.2.1
  have hI (i : Ten) : (centre W).comap (u i) =
      ofIdealTop ((J i).map (Scheme.ΓSpecIso (A i)).inv.hom) :=
    window_formula d (L i)
  have hW : ((centre W).support.compl : Set ↥(Plane K)).Nonempty := by
    have hO : Nonempty ↥(outside W) := actual_original_native_first_off_nonempty W d
    obtain ⟨z⟩ := hO
    exact ⟨z.val,z.property⟩
  let eH (i : Ten) : (Scheme.Modules.pullback (l i)).obj H.sheaf ≅
      Proj.twistingSheaf (grade (J i)) (m i : ℤ) :=
    Classical.choice (actual_native_open_exceptional_power_twist (J i) (x i)
      (hx i) (hxJ i) (l i) H (m i)
      (actual_original_first_weight_on_entire_native_Rees_window W m d (L i)))
  obtain ⟨_,_,_,eD,_⟩ := actual_original_first_native_weighted_ideal_direct_image K W d m
  have hD : Nonempty ((pushforward p).obj M ≅ siteTensor Q K₀.sheaf) :=
    actual_native_weighted_line_direct_image p Q H K₀ M hQ (Iso.refl _) eD
  have hDisj : Pairwise (fun i j : Ten =>
      Disjoint (((markedPoint (W i)).ker.support : Set ↥(Plane K)))
        (((markedPoint (W j)).ker.support : Set ↥(Plane K)))) := by
    intro i j hij
    have hs (a : Ten) : ((markedPoint (W a)).ker.support : Set ↥(Plane K)) =
        Set.range (markedPoint (W a)) := by
      rw [Scheme.Hom.support_ker,(markedPoint (W a)).isClosedEmbedding.isClosed_range.closure_eq]
    rw [hs i,hs j]
    exact ProjectiveMarks.disjoint (d hij)
  refine ⟨rfl,inferInstance,inferInstance,hM,hQ,?_,hD,rfl,hDisj,?_⟩
  · intro C hC heC
    obtain ⟨eC⟩ := heC
    have hC₁ : HasNativeCofinalFrames C.X₁ := by
      intro U z hz
      obtain ⟨V,hVU,hzV,⟨eV⟩⟩ := hM U z hz
      exact ⟨V,hVU,hzV,⟨eV ≪≫ (restrictFunctor V.ι).mapIso eC.symm⟩⟩
    exact actual_native_old_weighted_rees_pushforward_exact p Q hQ H C hC eC hC₁
      (centre W) hW (outside W) (plain W) hOff A J x hx hxJ hJ u l HC hCov hI m eH
  · exact actual_original_selected_plane_positive_quotient_lift K degree w

end
end EPI.Incidence.Coble.FirstNormalNativeWeight
