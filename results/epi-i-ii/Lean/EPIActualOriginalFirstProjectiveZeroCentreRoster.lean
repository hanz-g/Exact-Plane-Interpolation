import EPIActualOriginalFirstProjectiveZeroCentreGlobal
import EPIActualNativeProjectiveZeroCentreChart

/-! The fixed common-degree homogeneous generator family for the
actual first zero centre, using the same original ordered marks.
Its chart ideals and unit factors are exact. -/
namespace EPI.ActualOriginalFirstProjectiveZeroCentreRoster
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open EPI.ActualPolynomialProjectiveBaseChange EPI.ActualOriginalFirstProjectiveZeroMarkTransport
open EPI.ActualNativeProjectiveZeroCentreChart EPI.ActualNativeFirstHomogeneousZeroCentre
open EPI.ActualNativeHomogeneousCenterProductOverlap EPI.ActualOriginalFirstProjectiveZeroCentreGlobal
open BiranII.SecondCenterDisjointIdealBaseChange
open scoped AlgebraicGeometry Pointwise BigOperators
set_option autoImplicit false
noncomputable section
universe u w v
attribute [local instance] MvPolynomial.gradedAlgebra

variable {σ : Type w}
variable (k : Type (max u w)) [Field k] {Y : Scheme.{max u w}}
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable (e : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k))
variable (he : e ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ k) = π)
variable {ι : Type v} [Fintype ι] (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hp : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))


theorem actual_original_first_projective_zero_centre_roster [Finite σ] [Nonempty σ] [IsClosedImmersion e]
    (hd : Function.Injective (fun i => p i (⊥ : PrimeSpectrum k)))
    (I : (pullback π (originalParameterProjection k)).IdealSheafData)
    (hI : I = ⨅ i, (originalSurfaceZeroRosterMark π p hp i).ker) :
    ∃ F : Set (MvPolynomial σ (Polynomial k)), F.Finite ∧
      F ⊆ MvPolynomial.homogeneousSubmodule σ (Polynomial k) (Fintype.card ι) ∧
      I = (⨅ i, (nativeOriginalFirstProjectiveZeroMark k π e he p hp i).ker :
        (Proj (MvPolynomial.homogeneousSubmodule σ (Polynomial k))).IdealSheafData).comap
          (nativeOriginalFirstProjectiveScalarEmbedding k π e he) ∧
      (∀ b : σ, (⨅ i, (nativeOriginalFirstProjectiveZeroMark k π e he p hp i).ker :
        (Proj (MvPolynomial.homogeneousSubmodule σ (Polynomial k))).IdealSheafData).comap
          (nativeZeroCentreCoordinateChart k b) =
        Scheme.IdealSheafData.ofIdealTop
          ((Ideal.span ((⇑(nativeCenterChartEval (Polynomial k) b)) '' F)).map
            (Scheme.ΓSpecIso (CommRingCat.of
              (Away (MvPolynomial.homogeneousSubmodule σ (Polynomial k))
                (MvPolynomial.X b : MvPolynomial σ (Polynomial k))))).inv.hom)) ∧
      ∀ b c : σ, IsUnit (nativeCenterOverlapUnit (Polynomial k) b c) ∧
        ∀ h ∈ F,
          nativeCenterOverlapRight (Polynomial k) b c (nativeCenterChartEval (Polynomial k) c h) =
            nativeCenterOverlapLeft (Polynomial k) b c (nativeCenterChartEval (Polynomial k) b h) *
              (nativeCenterOverlapUnit (Polynomial k) b c) ^ Fintype.card ι := by
  classical
  obtain ⟨hDisj,hCentre⟩ :=
    actual_original_first_projective_zero_centre_global k π e he p hp hd I hI
  have hbase (i : ι) : (p i ≫ e) ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ k) =
      𝟙 (Spec (CommRingCat.of k)) := by rw [Category.assoc,he,hp i]
  choose l a _hNorm hPoint using fun i : ι =>
    actual_native_projective_zero_centre_chart_ideal k (p i ≫ e) (hbase i)
  let s : Finset ι := Finset.univ
  let Fᵢ (i : ι) : Set (MvPolynomial σ (Polynomial k)) :=
    nativeFirstZeroCentreForms (a i) (l i)
  let F : Set (MvPolynomial σ (Polynomial k)) := ∏ i ∈ s, Fᵢ i
  have hFin (i : ι) : (Fᵢ i).Finite := native_first_zero_centre_forms_finite (a i) (l i)
  have hDeg (i : ι) : Fᵢ i ⊆ MvPolynomial.homogeneousSubmodule σ (Polynomial k) 1 :=
    fun _ hh => native_first_zero_centre_forms_degree_one (a i) (l i) hh
  obtain ⟨hFF,hFD,_⟩ := actual_native_center_homogeneous_product_generators
    (Polynomial k) s Fᵢ hFin hDeg (Classical.choice ‹Nonempty σ›)
  let K (i : ι) := (nativeOriginalFirstProjectiveZeroMark k π e he p hp i).ker
  refine ⟨F,hFF,by simpa only [s,Finset.card_univ] using hFD,hCentre,?_,?_⟩
  · intro b
    let A := Away (MvPolynomial.homogeneousSubmodule σ (Polynomial k))
      (MvPolynomial.X b : MvPolynomial σ (Polynomial k))
    let c := nativeZeroCentreCoordinateChart k b
    let ψ := (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom
    let J (i : ι) : Ideal A :=
      Ideal.span ((⇑(nativeCenterChartEval (Polynomial k) b)) '' Fᵢ i)
    have hRead (i : ι) : (K i).comap c =
        Scheme.IdealSheafData.ofIdealTop ((J i).map ψ) := by
      change (nativeOriginalFirstProjectiveZeroMark k π e he p hp i).ker.comap
        (nativeZeroCentreCoordinateChart k b) = _
      rw [actual_original_first_projective_zero_mark_kernel k π e he p hp i]
      exact hPoint i b
    have hSpan : Ideal.span ((⇑(nativeCenterChartEval (Polynomial k) b)) '' F) =
        ∏ i ∈ s, J i :=
      (actual_native_center_homogeneous_product_generators
        (Polynomial k) s Fᵢ hFin hDeg b).2.2
    change (⨅ i, K i).comap c = Scheme.IdealSheafData.ofIdealTop
      ((Ideal.span ((⇑(nativeCenterChartEval (Polynomial k) b)) '' F)).map ψ)
    calc
      _ = (∏ i ∈ s, K i).comap c :=
        congrArg (fun J : (Proj (MvPolynomial.homogeneousSubmodule σ (Polynomial k))).IdealSheafData =>
          J.comap c) (disjoint_supported_ideal_iInf_eq_product K hDisj)
      _ = ∏ i ∈ s, (K i).comap c :=
        Scheme.IdealSheafData.comap_prod s K c
      _ = ∏ i ∈ s, Scheme.IdealSheafData.ofIdealTop ((J i).map ψ) :=
        Finset.prod_congr rfl (fun i _ => hRead i)
      _ = Scheme.IdealSheafData.ofIdealTop (∏ i ∈ s, (J i).map ψ) :=
        (Scheme.IdealSheafData.ofIdealTop_prod s (fun i => (J i).map ψ)).symm
      _ = Scheme.IdealSheafData.ofIdealTop ((∏ i ∈ s, J i).map ψ) :=
        congrArg Scheme.IdealSheafData.ofIdealTop (map_prod (Ideal.mapHom ψ) J s).symm
      _ = _ := congrArg (fun J : Ideal A => Scheme.IdealSheafData.ofIdealTop (J.map ψ))
        hSpan.symm
  · intro b c
    simpa only [s,Finset.card_univ] using
      (actual_native_center_homogeneous_product_overlap (Polynomial k) s Fᵢ hDeg b c)

end
end EPI.ActualOriginalFirstProjectiveZeroCentreRoster
