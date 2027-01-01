import EPIPaperISexticOriginalCobleGammaHomogeneousGlobalReadback
import EPIPaperIOriginalBinaryQuadraticObstructionHyperplane
import EPIFoundationAOriginalPolynomialTwistingGlobalSurjectivity
import EPIPaperISexticOriginalCobleDVRSecondEulerGammaOverK
import BiranIINativePushforwardGlobalSectionsCokernel

/-! Full native original global section image at k=0 of Paper I §13.3.
Every section of the actual pushed normalization twist has its unique
original homogeneous numerator. The actual native plane-to-normalization
map has range equal to the kernel of the ten actual normalized branch
differences, and for n<6 is injective. No rank independence is assumed. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace HomogeneousLocalization
open AlgebraicGeometry.Scheme.Modules
open EPI.ProjHomogeneousSectionFrame
open BiranII.NativePushforwardGlobalSectionsCokernel
open EPIPaperI.OriginalBinaryQuadraticObstructionHyperplane
  (actualOriginalBinaryHomogeneousGroundSections)
open scoped AlgebraicGeometry OriginalANormalizationActions
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]

def originalCobleNativeGammaHomogeneousEquiv (n : ℕ) :
    let Y := Proj (planeGrade K)
    let _ : Y.Over (Spec (CommRingCat.of K)) := ⟨Proj.toSpecCoeff (R := K) (planeGrade K)⟩
    OriginalAVeroneseNumerator K n ≃ₗ[K] Γ(gammaPushedTwist K n,⊤) := by
  intro Y overY
  let _ : Y.Over (Spec (CommRingCat.of K)) := overY
  let X := Proj (grade K)
  let _ : X.Over (Spec (CommRingCat.of K)) := ⟨Proj.toSpecCoeff (R := K) (grade K)⟩
  let ν := literalSexticOriginalToPlane K
  let _ : ν.IsOver (Spec (CommRingCat.of K)) :=
    ⟨originalCoble_literal_binary_to_plane_over_K K⟩
  exact (actualOriginalBinaryHomogeneousGroundSections K (6*n)).trans
    (nativeActualPushforwardGlobalSectionsEquiv K ν (gammaBinaryTwist K n)).symm

theorem original_coble_native_Gamma_homogeneous_equiv_apply (n : ℕ) :
    let Y := Proj (planeGrade K)
    let _ : Y.Over (Spec (CommRingCat.of K)) := ⟨Proj.toSpecCoeff (R := K) (planeGrade K)⟩
    ∀ G : OriginalAVeroneseNumerator K n,
      originalCobleNativeGammaHomogeneousEquiv K n G =
        homogeneousFrame (grade K) G.val G.property ((literalSexticOriginalToPlane K) ⁻¹ᵁ ⊤) := by
  intro Y overY G
  rfl

theorem original_coble_native_Gamma_map_homogeneous_readback (n : ℕ) :
    let Y := Proj (planeGrade K)
    let _ : Y.Over (Spec (CommRingCat.of K)) := ⟨Proj.toSpecCoeff (R := K) (planeGrade K)⟩
    ∀ p : ↥(planeGrade K n),
      nativeActualGroundSectionsMap K (originalGammaTwistGlobalMap K n)
        (homogeneousFrame (planeGrade K) p.val p.property ⊤) =
          originalCobleNativeGammaHomogeneousEquiv K n (literalSexticSubstitutionOnGrade K n p) := by
  intro Y overY p
  let _ : Y.Over (Spec (CommRingCat.of K)) := overY
  exact (original_coble_GammaTwistGlobalMap_on_homogeneous_form K n p).trans
    (original_coble_native_Gamma_homogeneous_equiv_apply K n
      (literalSexticSubstitutionOnGrade K n p)).symm

variable [CharZero K] [IsAlgClosed K]

/-- The actual normalized ordered pair differences of any native target
section, obtained by its canonical homogeneous numerator, not an assumed G. -/
def originalCobleNativeGammaPairDifferences (n : ℕ) :
    let Y := Proj (planeGrade K)
    let _ : Y.Over (Spec (CommRingCat.of K)) := ⟨Proj.toSpecCoeff (R := K) (planeGrade K)⟩
    Γ(gammaPushedTwist K n,⊤) →ₗ[K] (ActualE0PairIndex → K) := by
  intro Y overY
  let _ : Y.Over (Spec (CommRingCat.of K)) := overY
  exact (originalATenOrderedDifferences K).comp
    ((originalAVeroneseFraction K n).comp (originalCobleNativeGammaHomogeneousEquiv K n).symm.toLinearMap)

theorem original_coble_native_Gamma_pair_differences_apply (n : ℕ) :
    let Y := Proj (planeGrade K)
    let _ : Y.Over (Spec (CommRingCat.of K)) := ⟨Proj.toSpecCoeff (R := K) (planeGrade K)⟩
    ∀ (s : Γ(gammaPushedTwist K n,⊤)) (i : ActualE0PairIndex),
      originalCobleNativeGammaPairDifferences K n s i =
        originalOrderedABranchRead K (false,i)
          (originalAVeroneseFraction K n ((originalCobleNativeGammaHomogeneousEquiv K n).symm s)) -
        originalOrderedABranchRead K (true,i)
          (originalAVeroneseFraction K n ((originalCobleNativeGammaHomogeneousEquiv K n).symm s)) := by
  intro Y overY s i
  let _ : Y.Over (Spec (CommRingCat.of K)) := overY
  exact originalATenOrderedDifferences_apply K
    (originalAVeroneseFraction K n ((originalCobleNativeGammaHomogeneousEquiv K n).symm s)) i

private theorem planeForm_pairDifference_zero (n : ℕ) (p : ↥(planeGrade K n)) :
    originalATenOrderedDifferences K
      (originalAVeroneseFraction K n (literalSexticSubstitutionOnGrade K n p)) = 0 := by
  let G := literalSexticSubstitutionOnGrade K n p
  let b := originalAVeroneseFraction K n G
  have hq : (Submodule.Quotient.mk G : OriginalAVeroneseQuotient K n) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range.mpr ⟨p,rfl⟩)
  have hm := originalAVeroneseQuotientToNormalization_mk K n G
  rw [hq,map_zero] at hm
  have hmk : (Submodule.Quotient.mk b : OriginalANormalizationCokernel K) = 0 := hm.symm
  funext i
  have hread := originalANormalizationCokernelDifferences_mk K b i
  rw [hmk,map_zero] at hread
  exact (originalATenOrderedDifferences_apply K b i).trans hread.symm

/-- Full image = exact kernel on arbitrary actual native target sections. -/
theorem original_coble_native_Gamma_image_eq_pair_kernel (n : ℕ) :
    let Y := Proj (planeGrade K)
    let _ : Y.Over (Spec (CommRingCat.of K)) := ⟨Proj.toSpecCoeff (R := K) (planeGrade K)⟩
    LinearMap.range (nativeActualGroundSectionsMap K (originalGammaTwistGlobalMap K n)) =
      LinearMap.ker (originalCobleNativeGammaPairDifferences K n) := by
  intro Y overY
  let _ : Y.Over (Spec (CommRingCat.of K)) := overY
  let e := originalCobleNativeGammaHomogeneousEquiv K n
  let F := nativeActualGroundSectionsMap K (originalGammaTwistGlobalMap K n)
  let Δ := originalCobleNativeGammaPairDifferences K n
  change F.range = Δ.ker
  ext t
  constructor
  · rintro ⟨s,rfl⟩
    obtain ⟨p,hp⟩ := EPIFoundationA.OriginalPolynomialTwisting.globalToTwistingSheaf_surjective K n s
    let G := literalSexticSubstitutionOnGrade K n p
    have hΓ : F s = e G := (congrArg F hp.symm).trans
      (original_coble_native_Gamma_map_homogeneous_readback K n p)
    apply LinearMap.mem_ker.mpr
    change Δ (F s) = 0
    rw [hΓ]
    change originalATenOrderedDifferences K (originalAVeroneseFraction K n (e.symm (e G))) = 0
    rw [e.symm_apply_apply]
    exact planeForm_pairDifference_zero K n p
  · intro ht
    let G := e.symm t
    have hz : originalATenOrderedDifferences K (originalAVeroneseFraction K n G) = 0 :=
      LinearMap.mem_ker.mp ht
    have hPairs : ∀ i : ActualE0PairIndex,
        originalOrderedABranchRead K (false,i) (originalAVeroneseFraction K n G) =
        originalOrderedABranchRead K (true,i) (originalAVeroneseFraction K n G) := by
      intro i
      exact sub_eq_zero.mp ((originalATenOrderedDifferences_apply K
        (originalAVeroneseFraction K n G) i).symm.trans (congrFun hz i))
    obtain ⟨p,_,hΓ⟩ := original_coble_native_homogeneous_descent_of_equal_pairs K n G hPairs
    exact LinearMap.mem_range.mpr ⟨homogeneousFrame (planeGrade K) p.val p.property ⊤,
      hΓ.trans ((original_coble_native_Gamma_homogeneous_equiv_apply K n G).symm.trans
        (e.apply_symm_apply t))⟩

omit [IsAlgClosed K] in
/-- In the original bounded range the same native plane section map has
no kernel, not just the homogeneous polynomial representative map. -/
theorem original_coble_native_Gamma_map_injective_lt_six (n : ℕ) (hn : n < 6) :
    let Y := Proj (planeGrade K)
    let _ : Y.Over (Spec (CommRingCat.of K)) := ⟨Proj.toSpecCoeff (R := K) (planeGrade K)⟩
    Function.Injective (nativeActualGroundSectionsMap K (originalGammaTwistGlobalMap K n)) := by
  intro Y overY
  let _ : Y.Over (Spec (CommRingCat.of K)) := overY
  let e := originalCobleNativeGammaHomogeneousEquiv K n
  let F := nativeActualGroundSectionsMap K (originalGammaTwistGlobalMap K n)
  intro s t hst
  obtain ⟨p,hp⟩ := EPIFoundationA.OriginalPolynomialTwisting.globalToTwistingSheaf_surjective K n s
  obtain ⟨q,hq⟩ := EPIFoundationA.OriginalPolynomialTwisting.globalToTwistingSheaf_surjective K n t
  have hp' : F s = e (literalSexticSubstitutionOnGrade K n p) :=
    (congrArg F hp.symm).trans (original_coble_native_Gamma_map_homogeneous_readback K n p)
  have hq' : F t = e (literalSexticSubstitutionOnGrade K n q) :=
    (congrArg F hq.symm).trans (original_coble_native_Gamma_map_homogeneous_readback K n q)
  have hPQ : p = q := originalSexticSubstitutionOnGrade_injective_lt_six K n hn
    (e.injective (hp'.symm.trans (hst.trans hq')))
  exact hp.symm.trans ((congrArg (fun a : ↥(planeGrade K n) =>
    homogeneousFrame (planeGrade K) a.val a.property ⊤) hPQ).trans hq)

end EPIPaperISexticProj.E0AlgebraicSpecialization
