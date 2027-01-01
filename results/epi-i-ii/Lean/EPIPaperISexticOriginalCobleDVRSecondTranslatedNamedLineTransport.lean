import EPIPaperISexticOriginalCobleDVRSecondTranslatedSeamIsoToOriginal
import EPIPaperISexticOriginalCobleWNamedBidegreeCellFrames
import EPIActualNativePullbackTensorCofinalIso

/-! Transport the actual named O(2,1) on the unshifted W to the
new actual W. Horizontal projection changes by a literal graded
base automorphism, vertical projection is unchanged. The positive
twisting arrow is the existing native Proj adjoint on the same
degree-one cover, not an abstract invariant divisor degree. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory TopologicalSpace Scheme.Modules
open EPIPaperI.CobleSecondBlowupChart EPI.ActualOpenDualFrame EPI.ActualNativeFrameTransport
open EPI.ActualSiteTensorSection
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualTranslatedEulerCechArc K (1 : K)
private abbrev v₀ := originalCobleDVRActualEulerCechArc K
private abbrev W₁ := OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K)
private abbrev W₀ := OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v₀ K)
private abbrev D := OriginalCobleDVRActualGammaATranslatedEulerFrameData K
private abbrev T := standardBinaryTranslatedBaseReflection K
private abbrev B := Proj (grade K)
private abbrev H (n : ℤ) := Proj.twistingSheaf (grade K) n

omit [CharZero K] [IsAlgClosed K] in
private theorem binary_native_twist_frames (n : ℤ) : HasNativeCofinalFrames (H K n) :=
  proj_hasNativeCofinalFrames (fun i : Fin 2 => (MvPolynomial.X i : Poly K))
    (standardBinaryVar_mem K)
    (Proj.iSup_basicOpen_eq_top (grade K) (MvPolynomial.X : Fin 2 → Poly K)
      (MvPolynomial.irrelevant_eq_span_X (Fin 2) K).le) n

omit [CharZero K] [IsAlgClosed K] in
theorem original_Coble_translated_base_reflection_positive_twist (n : ℕ) :
    Nonempty ((pullback (T K).hom).obj (H K (n:ℤ)) ≅ H K (n:ℤ)) := by
  let F := standardBinaryLinearPairGraded K 1 1 0 (-1)
  obtain ⟨hF,hProj⟩ : ∃ hF : HomogeneousIdeal.irrelevant (grade K)≤(HomogeneousIdeal.irrelevant (grade K)).map F,
      Proj.map F hF=(T K).hom := by
    change ∃ hF, Proj.map F hF=Proj.map F _
    exact ⟨_,rfl⟩
  let a : Fin 2 → Poly K := MvPolynomial.X
  have cover : (⨆ i : Fin 2, Proj.basicOpen (grade K) (a i)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top (grade K) a (MvPolynomial.irrelevant_eq_span_X (Fin 2) K).le
  let _ : IsIso (Proj.actualPositiveTwistingArrow F hF n) :=
    Proj.actual_positive_twisting_arrow_isIso_of_degree_one_cover F hF n a
      (fun i => standardBinaryVar_mem K i) cover
  exact ⟨(pullbackCongr hProj.symm).app (H K (n:ℤ)) ≪≫ asIso (Proj.actualPositiveTwistingArrow F hF n)⟩

variable (A : D K) (Q : OriginalCobleDVRActualGammaATranslatedReferenceOrderedData K A)
variable (hm : OriginalCobleDVRActualTranslatedEulerMixedReferenceAgreement K A Q)
private abbrev F := (originalCobleDVRSecondTranslatedSeamIsoToOriginal K A Q hm).hom
private abbrev pz := originalCobleDVRActualTranslatedEulerProjection K A Q hm
private abbrev pz₀ := originalCobleDVRSecondActualEulerProjection K
private abbrev py := originalCobleDVRSecondWToBinaryGamma K (v K)
private abbrev py₀ := originalCobleDVRSecondWToBinaryGamma K (v₀ K)

theorem original_Coble_translated_actual_named_line_pullback (h q : ℕ) :
    Nonempty ((pullback (F K A Q hm)).obj (originalCobleWNamedBidegreeLine K (v₀ K) (pz₀ K) (h:ℤ) q) ≅
      originalCobleWNamedBidegreeLine K (v K) (pz K A Q hm) (h:ℤ) q) := by
  let F₁ := F K A Q hm
  let M := H K (h:ℤ)
  let N := H K (q:ℤ)
  let M₀ := (pullback (py₀ K)).obj M
  let N₀ := (pullback (pz₀ K)).obj N
  obtain ⟨eT⟩ := actual_native_pullback_tensor_iso_of_cofinal_frames F₁ M₀ N₀
    (pullback_hasNativeCofinalFrames (py₀ K) M (binary_native_twist_frames K (h:ℤ)))
    (pullback_hasNativeCofinalFrames (pz₀ K) N (binary_native_twist_frames K (q:ℤ)))
  obtain ⟨eR⟩ := original_Coble_translated_base_reflection_positive_twist K h
  have hY : F₁≫py₀ K=py K≫(T K).hom :=
    originalCobleDVRSecondTranslatedSeamIsoToOriginal_y K A Q hm
  have hZ : F₁≫pz₀ K=pz K A Q hm :=
    originalCobleDVRSecondTranslatedSeamIsoToOriginal_z K A Q hm
  let eY : (pullback F₁).obj M₀ ≅ (pullback (py K)).obj M :=
    (pullbackComp F₁ (py₀ K)).app M ≪≫ (pullbackCongr hY).app M ≪≫
      ((pullbackComp (py K) (T K).hom).app M).symm ≪≫ (pullback (py K)).mapIso eR
  let eZ : (pullback F₁).obj N₀ ≅ (pullback (pz K A Q hm)).obj N :=
    (pullbackComp F₁ (pz₀ K)).app N ≪≫ (pullbackCongr hZ).app N
  let eL := TauCeti.SheafOfModules.tensorProductCongrLeft (W₁ K).sheaf
    (N := (pullback F₁).obj N₀) eY
  let eV := TauCeti.SheafOfModules.tensorProductCongrRight (W₁ K).sheaf
    (M := (pullback (py K)).obj M) eZ
  exact ⟨eT ≪≫ eL ≪≫ eV⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
