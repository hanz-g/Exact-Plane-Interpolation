import EPIPaperIActualOriginalTenCenterX0A743
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop

/-! The true coefficient ring on the original native X₀ open, the powers
defining its Rees algebra, and the differently weighted projective point
kernels in that same coefficient ring. No geometric π is assumed. -/
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

namespace EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.PowerTransport

open EPIPaperI.ActualPlaneChartZero
open EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.A743

noncomputable section
universe u
variable {K : Type u} [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra

local instance nativeParamOpenImmersion (K : Type u) [Field K] :
    IsOpenImmersion (parameterization K) := by
  rw [parameterization_eq_inv_comp_ι K]
  infer_instance

/-- The affine index is the actual open image of the native parameterization. -/
def nativeX₀AffineOpen (K : Type u) [Field K] : (originalPlane K).affineOpens :=
  ⟨(parameterization K) ''ᵁ (⊤ : (affinePlane K).Opens),
    (isAffineOpen_top (affinePlane K)).image_of_isOpenImmersion (parameterization K)⟩

theorem nativeX₀AffineOpen_eq (K : Type u) [Field K] :
    (nativeX₀AffineOpen K).1 = originalOpen K := by
  let φ := parameterization K
  let ψ := (originalX₀ChartIso K).inv ≫ (originalOpen K).ι
  change φ ''ᵁ (⊤ : (affinePlane K).Opens) = originalOpen K
  refine (Scheme.Hom.image_top_eq_opensRange φ).trans ?_
  apply TopologicalSpace.Opens.ext
  change Set.range φ = ((originalOpen K) : Set (originalPlane K))
  have hr : Set.range φ = Set.range ψ :=
    congrArg (fun f : affinePlane K ⟶ originalPlane K => Set.range f)
      (parameterization_eq_inv_comp_ι K)
  refine hr.trans ?_
  exact congrArg (fun U : (originalPlane K).Opens => (U : Set (originalPlane K)))
    ((Scheme.Hom.opensRange_comp_of_isIso (originalX₀ChartIso K).inv (originalOpen K).ι).trans
      (originalOpen K).opensRange_ι)

/-- The canonical `appIso` followed by `ΓSpecIso`, not a fresh chart map. -/
def nativeX₀Coefficients (K : Type u) [Field K] :
    Γ(originalPlane K, (nativeX₀AffineOpen K).1) ≃+* Poly₂ K :=
  ((parameterization K).appIso ⊤).commRingCatIsoToRingEquiv.trans
    (Scheme.ΓSpecIso (CommRingCat.of (Poly₂ K))).commRingCatIsoToRingEquiv

private theorem native_map_ideal (I : (originalPlane K).IdealSheafData) :
    (I.ideal (nativeX₀AffineOpen K)).map (nativeX₀Coefficients K).toRingHom =
      ((I.comap (parameterization K)).ideal ⟨⊤, isAffineOpen_top (affinePlane K)⟩).comap
        (Scheme.ΓSpecIso (CommRingCat.of (Poly₂ K))).inv.hom := by
  let W : (affinePlane K).affineOpens := ⟨⊤, isAffineOpen_top (affinePlane K)⟩
  let φ := parameterization K
  let e := (φ.appIso (⊤ : (affinePlane K).Opens)).commRingCatIsoToRingEquiv
  let eS := (Scheme.ΓSpecIso (CommRingCat.of (Poly₂ K))).commRingCatIsoToRingEquiv
  let J : Ideal Γ(originalPlane K, φ ''ᵁ (⊤ : (affinePlane K).Opens)) :=
    I.ideal (nativeX₀AffineOpen K)
  have hι : (I.comap φ).ideal W = J.map e.toRingHom :=
    (Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion I φ W).trans
      (Ideal.comap_symm (I := J) e)
  change J.map (eS.toRingHom.comp e.toRingHom) = ((I.comap φ).ideal W).comap eS.symm.toRingHom
  calc
    _ = (J.map e.toRingHom).map eS.toRingHom :=
      (Ideal.map_map (I := J) e.toRingHom eS.toRingHom).symm
    _ = ((I.comap φ).ideal W).map eS.toRingHom :=
      congrArg (Ideal.map eS.toRingHom) hι.symm
    _ = _ := (Ideal.comap_symm (I := (I.comap φ).ideal W) eS).symm

/-- Every Rees degree is the power of the same original center. -/
theorem original_center_power_map (a b : Fin 10 → K)
    (I : (originalPlane K).IdealSheafData)
    (hI : I = ⨅ i, (originalPointX₀ (a i) (b i)).ker) (q : ℕ) :
    ((I.ideal (nativeX₀AffineOpen K)) ^ q).map (nativeX₀Coefficients K).toRingHom =
      EPI.MarkedCenter.center (fun i : Fin 10 => (a i, b i)) ^ q := by
  rw [Ideal.map_pow, native_map_ideal]
  exact congrArg (fun D : Ideal (Poly₂ K) => D ^ q)
    (originalTen_centerIdeal_X₀_eq_A743 a b I hI)

private theorem native_projective_mark_ideal_map (a b : K) :
    ((originalPointX₀ a b).ker.ideal (nativeX₀AffineOpen K)).map
      (nativeX₀Coefficients K).toRingHom = EPIOneMarkedRees.markedIdeal (a, b) := by
  let W : (affinePlane K).affineOpens := ⟨⊤, isAffineOpen_top (affinePlane K)⟩
  let S := Spec (CommRingCat.of K)
  let φ := parameterization K
  let α := affineSpecAt a b
  let m := originalPointX₀ a b
  let : IsOpenImmersion φ := nativeParamOpenImmersion K
  let : QuasiCompact m := by
    constructor
    intro V _ _
    exact (Set.toFinite (m ⁻¹' V : Set (PrimeSpectrum K))).isCompact
  have hp : IsPullback α (𝟙 S) φ m :=
    IsPullback.of_vert_isIso_mono ⟨(Category.id_comp m).symm⟩
  have hAff : α.ker.ideal W = (m.ker.ideal (nativeX₀AffineOpen K)).map
      (φ.appIso (⊤ : (affinePlane K).Opens)).hom.hom :=
    (Scheme.ker_ideal_of_isPullback_of_isOpenImmersion m α (𝟙 S) φ hp W).trans
      (Ideal.comap_symm ((φ.appIso (⊤ : (affinePlane K).Opens)).commRingCatIsoToRingEquiv))
  have hRest : (m.ker.comap φ).ideal W = α.ker.ideal W := by
    exact ((Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion m.ker φ W).trans
      (Ideal.comap_symm ((φ.appIso (⊤ : (affinePlane K).Opens)).commRingCatIsoToRingEquiv))).trans
      hAff.symm
  let e := (Scheme.ΓSpecIso (CommRingCat.of (Poly₂ K))).commRingCatIsoToRingEquiv
  let z : Poly₂ K →+* Γ(affinePlane K, ⊤) := e.symm.toRingHom
  let J : Ideal (Poly₂ K) := RingHom.ker (pointEval a b).toRingHom
  have hK : α.ker.ideal W = J.map z :=
    Scheme.Hom.ker_Spec_map_ideal_top (CommRingCat.ofHom (pointEval a b).toRingHom)
  have hz : Function.Bijective z := e.symm.bijective
  rw [native_map_ideal]
  change ((m.ker.comap φ).ideal W).comap z = _
  calc
    _ = (J.map z).comap z := congrArg (Ideal.comap z) (hRest.trans hK)
    _ = J := Ideal.comap_map_of_bijective z hz
    _ = EPIOneMarkedRees.markedIdeal (a, b) := originalPointEval_ker_eq_markedIdeal a b

/-- The genuine weighted ideal on the original projective plane, with
individual exponents rather than a common power of the reduced center. -/
theorem original_weighted_center_map (a b : Fin 10 → K) (n : Fin 10 → ℕ) :
    ((⨅ i : Fin 10, (originalPointX₀ (a i) (b i)).ker ^ n i).ideal
        (nativeX₀AffineOpen K)).map (nativeX₀Coefficients K).toRingHom =
      EPI.PolynomialJet.intersection n (fun i => (a i, b i)) := by
  let e := nativeX₀Coefficients K
  let M : Fin 10 → Ideal (Poly₂ K) := fun i => EPIOneMarkedRees.markedIdeal (a i, b i) ^ n i
  let F : Fin 10 → (originalPlane K).IdealSheafData :=
    fun i => (originalPointX₀ (a i) (b i)).ker ^ n i
  have hF (i : Fin 10) :
      (F i).ideal (nativeX₀AffineOpen K) = (M i).comap e.toRingHom := by
    have hMap : ((F i).ideal (nativeX₀AffineOpen K)).map e.toRingHom = M i := by
      change (((originalPointX₀ (a i) (b i)).ker ^ n i).ideal
        (nativeX₀AffineOpen K)).map e.toRingHom = M i
      rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, Ideal.map_pow]
      exact congrArg (fun D : Ideal (Poly₂ K) => D ^ n i)
        (native_projective_mark_ideal_map (a i) (b i))
    exact (Ideal.comap_map_of_bijective _ e.bijective).symm.trans
      (congrArg (Ideal.comap e.toRingHom) hMap)
  change ((iInf F).ideal (nativeX₀AffineOpen K)).map e.toRingHom = iInf M
  rw [Scheme.IdealSheafData.ideal_iInf F, iInf_apply]
  have hh := congrArg (fun G : Fin 10 → Ideal Γ(originalPlane K, (nativeX₀AffineOpen K).1) =>
    iInf G) (funext hF)
  rw [hh]
  exact Ideal.map_iInf_comap_of_surjective _ e.surjective M

end
end EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.PowerTransport
