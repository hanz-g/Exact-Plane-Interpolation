import EPIPaperIActualX1FiniteRosterOffMark
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! On the actual X₀ coordinate chart, the genuine intersection of ten
projective point kernels reads back as the intersection of their original
polynomial evaluation kernels. This has no blowup or unknown π input. -/
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

namespace EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0

open EPIPaperI.ActualPlaneChartZero
open EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark

noncomputable section
universe u
variable {K : Type u} [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem point_qc {Y : Scheme.{u}} (m : Spec (CommRingCat.of K) ⟶ Y) :
    QuasiCompact m := by
  constructor
  intro V _ _
  exact (Set.toFinite (m ⁻¹' V : Set (PrimeSpectrum K))).isCompact

private theorem native_X₀_point_kernel_restrict (a b : K)
    (W : (affinePlane K).affineOpens)
    [IsOpenImmersion (parameterization K)] :
    (affineSpecAt a b).ker.ideal W =
      ((originalPointX₀ a b).ker.ideal
        ⟨(parameterization K) ''ᵁ W, W.property.image_of_isOpenImmersion _⟩).comap
        ((parameterization K).appIso W).inv.hom := by
  let S := Spec (CommRingCat.of K)
  let α := affineSpecAt a b
  let φ := parameterization K
  let m := α ≫ φ
  let : QuasiCompact m := point_qc m
  have h : IsPullback α (𝟙 S) φ m :=
    IsPullback.of_vert_isIso_mono ⟨(Category.id_comp m).symm⟩
  exact Scheme.ker_ideal_of_isPullback_of_isOpenImmersion m α (𝟙 S) φ h W

private theorem native_affine_point_kernel_atTop (a b : K) :
    ((affineSpecAt a b).ker.ideal ⟨⊤, isAffineOpen_top (affinePlane K)⟩).comap
        (Scheme.ΓSpecIso (CommRingCat.of (Poly₂ K))).inv.hom =
      RingHom.ker (pointEval a b).toRingHom := by
  let A := CommRingCat.of (Poly₂ K)
  let k := CommRingCat.of K
  let e := CommRingCat.ofHom (pointEval a b).toRingHom
  let α := affineSpecAt a b
  let : QuasiCompact α := point_qc α
  rw [Scheme.Hom.ker_apply]
  ext x
  simp only [Ideal.mem_comap, RingHom.mem_ker]
  change α.appTop.hom ((Scheme.ΓSpecIso A).inv.hom x) = 0 ↔ pointEval a b x = 0
  have hn : (Scheme.ΓSpecIso A).inv ≫ α.appTop = e ≫ (Scheme.ΓSpecIso k).inv :=
    (Scheme.ΓSpecIso_inv_naturality e).symm
  have hval : α.appTop.hom ((Scheme.ΓSpecIso A).inv.hom x) =
      (Scheme.ΓSpecIso k).inv.hom (pointEval a b x) :=
    congrArg (fun f : A ⟶ Γ(Spec k, ⊤) => f.hom x) hn
  rw [hval]
  exact map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso k).inv).1

/-- Genuine pullback of the given original center along the existing
parameterization of D₊(X₀), read in the very same polynomial coordinates. -/
theorem originalTen_centerIdeal_X₀ (a b : Fin 10 → K)
    (I : (originalPlane K).IdealSheafData)
    (hI : I = ⨅ i, (originalPointX₀ (a i) (b i)).ker) :
    ((I.comap (parameterization K)).ideal ⟨⊤, isAffineOpen_top (affinePlane K)⟩).comap
        (Scheme.ΓSpecIso (CommRingCat.of (Poly₂ K))).inv.hom =
      ⨅ i, RingHom.ker (pointEval (a i) (b i)).toRingHom := by
  let A := affinePlane K
  let W : A.affineOpens := ⟨⊤, isAffineOpen_top A⟩
  let φ := parameterization K
  let : IsOpenImmersion φ := by
    rw [show φ = (originalX₀ChartIso K).inv ≫ (originalOpen K).ι from
      parameterization_eq_inv_comp_ι K]
    infer_instance
  let J : Fin 10 → (originalPlane K).IdealSheafData :=
    fun i => (originalPointX₀ (a i) (b i)).ker
  have hInf : (I.comap φ).ideal W =
      ⨅ i, (affineSpecAt (a i) (b i)).ker.ideal W := by
    rw [show I = iInf J from hI]
    rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion (iInf J) φ W,
      Scheme.IdealSheafData.ideal_iInf J, iInf_apply, Ideal.comap_iInf]
    exact congrArg (fun F : Fin 10 → Ideal Γ(A, ⊤) => iInf F)
      (funext fun i => (native_X₀_point_kernel_restrict (a i) (b i) W).symm)
  change ((I.comap φ).ideal W).comap _ = _
  rw [hInf, Ideal.comap_iInf]
  exact congrArg (fun F : Fin 10 → Ideal (Poly₂ K) => iInf F)
    (funext fun i => native_affine_point_kernel_atTop (a i) (b i))

end
end EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0
