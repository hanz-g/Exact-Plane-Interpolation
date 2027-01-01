import EPIPaperISexticOriginalCobleDVRActualEulerBranchCellComparison
import EPIPaperISexticOriginalCobleDVRSecondActualEulerSeamCanonicalGenerators
import EPIPaperISexticOriginalCobleDVRSecondActualEveryNativeRowAffineRead

/-! The original finite Euler branch affine open has the genuine
canonical polynomial image and physical native row ambient image,
on the exact same chosen Γ_A frame. The indicated common image is
nonempty by the original branch point; no arbitrary density premise. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite BiranII
open EPIPaperI.CobleSecondBlowupChart EPI.ActualAffineOpenSpecRingRead
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev A := originalCobleDVRActualEulerChosenFrame K
private abbrev Q := originalCobleDVRActualEulerChosenFiniteOrdered K
private abbrev U := originalCobleDVRActualGammaAFrameUnitOpen K (A K)
private abbrev J := (originalCobleDVRSecondCenter K (v K)).ideal (U K)
private abbrev D := OriginalCobleDVRSecondCentreAffineRing K (v K) (U K)
private abbrev B := CommRingCat.of (actualReesChart (J K) (Q K).s)
private abbrev C := CommRingCat.of ((K[X])[X])
private abbrev L (i : ActualE0BranchIndex) := CommRingCat.of (originalCobleActualEulerBranchLocalRing K i)
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K)
private abbrev X := OriginalCobleDVRSecondGlobalRees K (v K)
private abbrev b := originalCobleDVRSecondGlobalDegreeOneArrow K (v K) (U K) (Q K).s
private abbrev c := originalCobleDVRSecondActualEulerPolynomialCell K 1 0
private abbrev V := (originalCobleDVRSecondActualEveryNativeRowAffine K (v K) (U K) (Q K).s).val
private abbrev O := originalActualEulerSeamCellOpen K 1 0
private abbrev k (e : D K ≃+* SrcA K) (i : ActualE0BranchIndex) : B K ⟶ L K i :=
  CommRingCat.ofHom ((originalCobleDVRActualEulerBranchNativeRingMap K (A K) (Q K) e i).comp
    (nativeExceptionalChartQuotient (J K) (Q K).s))
private abbrev q (i : ActualE0BranchIndex) : C K ⟶ L K i := CommRingCat.ofHom (algebraMap _ _)
private abbrev f := originalCobleDVRSecondGlobalWToSecond K (v K)
private abbrev s (i : ActualE0BranchIndex) := Spec.map (q K i)≫c K
local instance chosenFiniteGraphOpenDatanativeRowOpen : IsOpenImmersion (b K) :=
  @IsOpenImmersion.comp _ _ _
    (ambientNativeChartArrow (J K) (Q K).s) (originalCobleDVRSecondGlobalReesChart K (v K) (U K))
    (nativeAmbientChart_isOpenImmersion (J K) (Q K).s)
    (originalCobleDVRSecondGlobalReesChart_isOpenImmersion K (v K) (U K))
local instance chosenFiniteGraphOpenDatabranchLocalizationOpen (i : ActualE0BranchIndex) : IsOpenImmersion (Spec.map (q K i)) := by
  change IsOpenImmersion (Spec.map (CommRingCat.ofHom
    (algebraMap ((K[X])[X]) (Localization.Away (originalCobleActualEulerBranchDenominator K i)))))
  infer_instance
local instance chosenFiniteGraphOpenDatabranchImageOpen (i : ActualE0BranchIndex) : IsOpenImmersion (s K i) :=
  @IsOpenImmersion.comp _ _ _ (Spec.map (q K i)) (c K) inferInstance inferInstance
private theorem hC : (c K).opensRange=O K := original_actual_Euler_seam_cell_range K 1 0

theorem original_Coble_W_chosen_finite_branch_structural_open_data
    (e : D K ≃+* SrcA K) (i : ActualE0BranchIndex)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom)≫
      originalCobleDVRSecondCenterAffineChart K (v K) (U K)=originalCobleGammaConormalAChart K) :
    IsOpenImmersion (s K i) ∧ (s K i).opensRange≤(f K)⁻¹ᵁ V K ∧
      (s K i).opensRange≤O K ∧ ((s K i).opensRange : Set (W K)).Nonempty ∧
      s K i≫f K=Spec.map (k K e i)≫b K := by
  let q₀ := CommRingCat.ofHom (nativeExceptionalChartQuotient (J K) (Q K).s)
  let m₀ := CommRingCat.ofHom (originalCobleDVRActualEulerBranchNativeRingMap K (A K) (Q K) e i)
  have hmap : Spec.map (k K e i)=Spec.map m₀≫Spec.map q₀ :=
    Spec.map_comp q₀ m₀
  have hTri := originalCobleDVRActualEulerBranch_ambient_g_factorization K e i he
  have hScomp : s K i≫f K=Spec.map (k K e i)≫b K :=
    (Category.assoc _ _ _).trans (hTri.symm.trans
      ((Category.assoc _ _ _).symm.trans (congrArg (·≫b K) hmap.symm)))
  have hOpen : IsOpenImmersion (s K i) := inferInstance
  have hA : (s K i).opensRange≤(f K)⁻¹ᵁ V K := by
    intro x hx
    obtain ⟨p,hp⟩ := Scheme.Hom.mem_opensRange.mp hx
    apply (Scheme.Hom.mem_preimage (f K)).mpr
    change (f K) x∈(b K).opensRange
    exact Scheme.Hom.mem_opensRange.mpr ⟨Spec.map (k K e i) p,
      (Scheme.Hom.comp_apply (Spec.map (k K e i)) (b K) p).symm.trans
        ((congrArg (fun a => a p) hScomp.symm).trans
          ((Scheme.Hom.comp_apply (s K i) (f K) p).trans (congrArg (f K) hp)))⟩
  have hD : (s K i).opensRange≤O K := by
    intro x hx
    obtain ⟨p,hp⟩ := Scheme.Hom.mem_opensRange.mp hx
    exact (congrArg (fun U : (W K).Opens => x∈U) (hC K)).mp
      (Scheme.Hom.mem_opensRange.mpr ⟨Spec.map (q K i) p,
        (Scheme.Hom.comp_apply (Spec.map (q K i)) (c K) p).symm.trans hp⟩)
  let p : Spec (L K i) := Spec.map (CommRingCat.ofHom (originalCobleActualEulerBranchPointRead K i))
    (Classical.choice (inferInstance : Nonempty (Spec (CommRingCat.of K))))
  exact ⟨hOpen,hA,hD,⟨s K i p,Scheme.Hom.mem_opensRange.mpr ⟨p,rfl⟩⟩,hScomp⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
