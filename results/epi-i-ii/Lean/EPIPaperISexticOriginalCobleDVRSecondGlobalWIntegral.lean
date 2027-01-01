import EPIPaperISexticOriginalCobleDVRSecondGlobalWPairCover
import EPIPaperISexticOriginalCobleStrictTransformIntegralFromPuncture
import EPIActualOpenCoverIntegral

/-! The whole actual original W is integral, before any global
product presentation. The actual native pair cover and its true maps
to original Gamma are used on every overlap. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open EPIPaperI.CobleSecondBlowupChart EPI.ActualOpenCoverIntegral
open scoped AlgebraicGeometry
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K v
private abbrev Γ := OriginalCobleActualStrictTransform K
private abbrev p := originalCobleDVRSecondGlobalWToGamma K v
private abbrev j (r : OriginalCobleDVRSecondCentralPairIndex K v) :=
  originalCobleDVRSecondCenterAffineChart K v r.U
private abbrev D (r : OriginalCobleDVRSecondCentralPairIndex K v) :=
  OriginalCobleDVRSecondCentreAffineRing K v r.U
private abbrev Y (r : OriginalCobleDVRSecondCentralPairIndex K v) :=
  pullback (j K v r) (p K v)
private abbrev g (r : OriginalCobleDVRSecondCentralPairIndex K v) :=
  pullback.snd (j K v r) (p K v)

local instance W_center_affine_isOpenImmersion (U : (originalCobleDVRFirstGlued K v).affineOpens) :
    IsOpenImmersion (originalCobleDVRSecondCenterAffineChart K v U) :=
  originalCobleDVRSecondCenterAffineChart_isOpenImmersion K v U

local instance W_pair_snd_isOpenImmersion (r : OriginalCobleDVRSecondCentralPairIndex K v) :
    IsOpenImmersion (g K v r) := by
  change IsOpenImmersion (pullback.snd (j K v r) (p K v))
  infer_instance

private theorem W_pair_integral_of_nonempty
    (r : OriginalCobleDVRSecondCentralPairIndex K v) (hr : Nonempty (Y K v r)) :
    IsIntegral (Y K v r) := by
  let _ : IsIntegral (Γ K) := originalCobleActualStrictTransform_isIntegral_fromPuncture K
  let _ : Nonempty (Spec (CommRingCat.of (D K v r))) :=
    Nonempty.map (pullback.fst (j K v r) (p K v)) hr
  let _ : IsDomain (D K v r) :=
    (affine_isIntegral_iff (CommRingCat.of (D K v r))).mp (isIntegral_of_isOpenImmersion (j K v r))
  obtain ⟨e,_⟩ := originalCobleDVRSecondGlobalW_binaryProj_on_pair K v r
  let _ : IsIntegral (standardBinaryProj (D K v r)) := standardBinaryProj_isIntegral (D K v r)
  exact IsIntegral.of_isIso e.inv

private theorem W_pair_range_iff
    (r : OriginalCobleDVRSecondCentralPairIndex K v) (w : W K v) :
    w ∈ Set.range (g K v r) ↔ p K v w ∈ (j K v r).opensRange := by
  have hr : w ∈ Set.range (g K v r) ↔ p K v w ∈ Set.range (j K v r) :=
    Iff.of_eq (congrArg (fun s : Set (W K v) => w ∈ s) (Scheme.Pullback.range_snd (j K v r) (p K v)))
  exact hr.trans Scheme.Hom.mem_opensRange.symm

theorem originalCobleDVRSecondGlobalW_isIntegral : IsIntegral (W K v) := by
  let _ : IsIntegral (Γ K) := originalCobleActualStrictTransform_isIntegral_fromPuncture K
  let C := originalCobleDVRSecondGlobalW_nativePairOpenCover K v
  let x : Γ K := Classical.choice inferInstance
  obtain ⟨r₀,hx,_⟩ := originalCobleDVRSecondGlobalW_locally_binaryProj_over_Gamma K v x
  obtain ⟨a,ha⟩ := hx
  obtain ⟨z,_⟩ := originalCobleDVRSecondGlobalW_pair_fst_surjective K v r₀ a
  have hC (r : C.I₀) : Nonempty (C.X r) → IsIntegral (C.X r) :=
    W_pair_integral_of_nonempty K v r
  refine integral_of_reference_open_cover C hC r₀ ⟨z⟩ ?_
  intro r hr
  let a' := pullback.fst (j K v r) (p K v) (Classical.choice hr)
  have h₀ : ((j K v r₀).opensRange : Set (Γ K)).Nonempty :=
    ⟨x,Scheme.Hom.mem_opensRange.mpr ⟨a,ha⟩⟩
  have h₁ : ((j K v r).opensRange : Set (Γ K)).Nonempty :=
    ⟨j K v r a',Scheme.Hom.mem_opensRange.mpr ⟨a',rfl⟩⟩
  obtain ⟨y,hy,hy₀⟩ := nonempty_preirreducible_inter
    (j K v r).opensRange.isOpen (j K v r₀).opensRange.isOpen h₁ h₀
  obtain ⟨w,hw⟩ := originalCobleDVRSecondGlobalW_projection_surjective K v y
  have hwr : w ∈ Set.range (g K v r) := (W_pair_range_iff K v r w).mpr
    ((congrArg (fun y : Γ K => y ∈ (j K v r).opensRange) hw).mpr hy)
  obtain ⟨e,he⟩ := hwr
  have hwr₀ : w ∈ Set.range (g K v r₀) := (W_pair_range_iff K v r₀ w).mpr
    ((congrArg (fun y : Γ K => y ∈ (j K v r₀).opensRange) hw).mpr hy₀)
  refine ⟨e,?_⟩
  change g K v r e ∈ (g K v r₀).opensRange
  rw [he]
  exact Scheme.Hom.mem_opensRange.mpr hwr₀

end EPIPaperISexticProj.E0AlgebraicSpecialization
