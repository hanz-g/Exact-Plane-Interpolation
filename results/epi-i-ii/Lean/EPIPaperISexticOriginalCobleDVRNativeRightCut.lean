import EPIPaperISexticOriginalCobleDVRPlaneCartesian
import EPIPaperISexticOriginalCobleDVRProjectiveCenter
import EPIPaperISexticOriginalCobleDVRProjectiveMarkCut

/-! The right arm of the original first Coble family specializes on
the very same coefficient fibre. The two opens are the complements
of the actual projective ideals of the original ten graph sections
and their original ten specializations. No first-family glue is
used in or replaced by this module. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EPIPaperI.ActualPlaneChartZero.NativeScheme (originalPlane)
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenBase (centerComplement)
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
  (v : Fin 10 → K × K)

local notation "P₀" => originalPlane K
local notation "P" => originalCobleDVRPlane K
local notation "G₀" => EPIPaperI.ActualPlaneChartZero.grade K
local notation "G" => originalCobleDVRPlaneGrading K
local notation "Dvr" => PowerSeries K
local notation "S₀" => Spec (CommRingCat.of K)
local notation "S" => Spec (CommRingCat.of Dvr)
local notation "ρ" => Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R := K)))
local notation "σ" => originalCobleDVRPlaneCut K
local notation "c₀" => Proj.toSpecCoeff (R := K) G₀
local notation "c" => Proj.toSpecCoeff (R := Dvr) G
local notation "m" i:arg => originalCobleDVRProjectiveMark K v i

/-- The exact open for the relative identity arm, before any gluing. -/
abbrev originalCobleDVRNativeRightOpen : (P).Opens :=
  (originalCobleDVRProjectiveCenter K v).support.compl

local notation "V" => originalCobleDVRNativeRightOpen K v
local notation "V₀" => centerComplement (originalCobleOldCenterIdeal K)

private theorem finiteKernelSupport {X T : Scheme.{u}} (a : Fin 10 → (T ⟶ X))
    (ha : ∀ i : Fin 10, IsClosedImmersion (a i)) :
    (((⨅ i : Fin 10, (a i).ker) : X.IdealSheafData).support : Set X) =
      ⋃ i : Fin 10, Set.range (a i) := by
  let J : Fin 10 → X.IdealSheafData := fun i => (a i).ker
  have hMark (i : Fin 10) : ((J i).support : Set X) = Set.range (a i) := by
    let _ : IsClosedImmersion (a i) := ha i
    let _ : QuasiCompact (a i) := inferInstance
    change ((a i).ker.support : Set X) = Set.range (a i)
    rw [Scheme.Hom.support_ker, (a i).isClosedEmbedding.isClosed_range.closure_eq]
  have h :
      (((⨅ i : Fin 10, J i ^ (1 : ℕ)) : X.IdealSheafData).support : Set X) =
        {x | ∃ i : Fin 10, (1 : ℕ) ≠ 0 ∧ x ∈ (J i).support} :=
    EPI.SchemeWeightedIdealSupport.support_iInf_powers J (fun _ : Fin 10 => (1 : ℕ))
  have h' :
      (((⨅ i : Fin 10, J i) : X.IdealSheafData).support : Set X) =
        {x | ∃ i : Fin 10, (1 : ℕ) ≠ 0 ∧ x ∈ (J i).support} := by
    simpa only [pow_one] using h
  change (((⨅ i : Fin 10, J i) : X.IdealSheafData).support : Set X) = _
  refine h'.trans ?_
  apply Set.ext
  intro x
  constructor
  · rintro ⟨i, _, hi⟩
    have hi' : x ∈ Set.range (a i) := Eq.mp (congrArg (fun Q : Set X => x ∈ Q) (hMark i)) hi
    exact Set.mem_iUnion.mpr ⟨i, hi'⟩
  · intro hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    have hi' : x ∈ (J i).support := Eq.mpr (congrArg (fun Q : Set X => x ∈ Q) (hMark i)) hi
    exact ⟨i, by decide, hi'⟩

theorem originalCobleDVRProjectiveCenter_support_ranges :
    ((originalCobleDVRProjectiveCenter K v).support : Set P) =
      ⋃ i : Fin 10, Set.range (m i) :=
  finiteKernelSupport (fun i : Fin 10 => m i) (originalCobleDVRProjectiveMark_isClosedImmersion K v)

/-- Specialization of the actual complement, not a replacement open
obtained by merely comparing generic points. -/
theorem originalCobleDVRPlaneCut_preimage_nativeRight :
    (σ) ⁻¹ᵁ V = V₀ := by
  let a (i : Fin 10) : S₀ ⟶ P₀ :=
    originalY0MarkedFieldPoint K (originalCobleFinTenOrder i) ≫
      literalSexticOriginalQuotientToPlane K
  let byCoeff : S₀ ⟶ S := ρ
  let cut : P₀ ⟶ P := σ
  let _ : IsClosedImmersion byCoeff :=
    IsClosedImmersion.spec_of_surjective
      (CommRingCat.ofHom (PowerSeries.constantCoeff (R := K))) PowerSeries.constantCoeff_surj
  let _ : IsClosedImmersion cut :=
    MorphismProperty.of_isPullback (originalCobleDVRPlaneCut_cartesian K).flip
      (inferInstance : IsClosedImmersion byCoeff)
  have hcut : cut ≫ c = c₀ ≫ byCoeff := (originalCobleDVRPlaneCut_cartesian K).w
  have hsect (i : Fin 10) : m i ≫ c = 𝟙 S :=
    originalCobleDVRProjectiveMark_is_section K v i
  have hmark (i : Fin 10) : byCoeff ≫ m i = a i ≫ cut :=
    originalCobleDVRProjectiveMark_central_read K v i
  have hpoint (i : Fin 10) (z : S₀) :
      a i z = originalCobleMarkedPlanePoint K (originalCobleFinTenOrder i) := by
    let q := originalY0MarkedFieldPoint K (originalCobleFinTenOrder i)
    let j := literalSexticOriginalQuotientToPlane K
    let _ : Subsingleton S₀ := inferInstanceAs (Subsingleton (PrimeSpectrum K))
    have e : z = originalY0FieldOrigin K := Subsingleton.elim _ _
    calc
      a i z = j (q z) := Scheme.Hom.comp_apply q j z
      _ = j (q (originalY0FieldOrigin K)) := congrArg (fun w : S₀ => j (q w)) e
      _ = _ := congrArg j (originalY0MarkedFieldPoint_read K (originalCobleFinTenOrder i))
  have hUnion (x : P₀) : cut x ∈ (⋃ i : Fin 10, Set.range (m i)) ↔
      x ∈ Set.range (originalCobleMarkedPlanePoint K) := by
    constructor
    · intro hx
      obtain ⟨i,y,hy⟩ := Set.mem_iUnion.mp hx
      let z := c₀ x
      have hy' : y = byCoeff z := calc
        y = (m i ≫ c) y := (congrArg (fun q : S ⟶ S => q y) (hsect i)).symm
        _ = c ((m i) y) := Scheme.Hom.comp_apply (m i) c y
        _ = c (cut x) := congrArg c hy
        _ = (cut ≫ c) x := (Scheme.Hom.comp_apply cut c x).symm
        _ = (c₀ ≫ byCoeff) x := congrArg (fun q : P₀ ⟶ S => q x) hcut
        _ = byCoeff z := Scheme.Hom.comp_apply c₀ byCoeff x
      have he : cut (a i z) = cut x := calc
        _ = (a i ≫ cut) z := (Scheme.Hom.comp_apply (a i) cut z).symm
        _ = (byCoeff ≫ m i) z := congrArg (fun q : S₀ ⟶ P => q z) (hmark i).symm
        _ = (m i) (byCoeff z) := Scheme.Hom.comp_apply byCoeff (m i) z
        _ = (m i) y := congrArg (fun w : S => (m i) w) hy'.symm
        _ = cut x := hy
      exact ⟨originalCobleFinTenOrder i, (hpoint i z).symm.trans (cut.isClosedEmbedding.injective he)⟩
    · rintro ⟨j,hj⟩
      let i := (originalCobleFinTenOrder).symm j
      let z := originalY0FieldOrigin K
      have he : a i z = x := (hpoint i z).trans
        ((congrArg (originalCobleMarkedPlanePoint K) (originalCobleFinTenOrder.apply_symm_apply j)).trans hj)
      refine Set.mem_iUnion.mpr ⟨i,byCoeff z,?_⟩
      calc
        (m i) (byCoeff z) = (byCoeff ≫ m i) z := (Scheme.Hom.comp_apply byCoeff (m i) z).symm
        _ = (a i ≫ cut) z := congrArg (fun q : S₀ ⟶ P => q z) (hmark i)
        _ = cut (a i z) := Scheme.Hom.comp_apply (a i) cut z
        _ = cut x := congrArg cut he
  apply TopologicalSpace.Opens.ext
  apply Set.ext
  intro x
  change cut x ∉ ((originalCobleDVRProjectiveCenter K v).support : Set P) ↔
    x ∉ ((originalCobleOldCenterIdeal K).support : Set P₀)
  rw [originalCobleDVRProjectiveCenter_support_ranges K v, originalCobleOldCenter_support_eq K]
  exact not_congr (hUnion x)

/-- True right arm of coefficient specialization, with actual source
the original old centre-complement scheme. -/
def originalCobleDVRNativeRightCut :
    Scheme.Opens.toScheme (X := P₀) V₀ ⟶ Scheme.Opens.toScheme (X := P) V :=
  (Scheme.isoOfEq (originalPlane K) (originalCobleDVRPlaneCut_preimage_nativeRight K v).symm).hom ≫
    morphismRestrict (σ) V

theorem originalCobleDVRNativeRightCut_plane_cartesian :
    IsPullback (originalCobleDVRNativeRightCut K v) (Scheme.Opens.ι (X := P₀) V₀)
      (Scheme.Opens.ι (X := P) V) (σ) := by
  let e := Scheme.isoOfEq (originalPlane K) (originalCobleDVRPlaneCut_preimage_nativeRight K v).symm
  refine (isPullback_morphismRestrict (σ) V).of_iso'
    e (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · have h : e.hom ≫ morphismRestrict (σ) V = originalCobleDVRNativeRightCut K v := rfl
    exact h.trans (Category.comp_id _).symm
  · exact (Scheme.isoOfEq_hom_ι P₀ (originalCobleDVRPlaneCut_preimage_nativeRight K v).symm).trans
      (Category.comp_id _).symm
  · exact (Category.id_comp _).trans (Category.comp_id _).symm
  · exact (Category.id_comp _).trans (Category.comp_id _).symm

theorem originalCobleDVRNativeRightCut_coeff_fibre :
    IsPullback (originalCobleDVRNativeRightCut K v) (Scheme.Opens.ι (X := P₀) V₀ ≫ c₀)
      (Scheme.Opens.ι (X := P) V ≫ c) ρ :=
  (originalCobleDVRNativeRightCut_plane_cartesian K v).paste_vert
    (originalCobleDVRPlaneCut_cartesian K)

end EPIPaperISexticProj.E0AlgebraicSpecialization
