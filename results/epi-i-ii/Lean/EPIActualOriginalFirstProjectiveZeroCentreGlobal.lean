import EPIActualOriginalFirstProjectiveZeroMarkTransport
import BiranIISecondCenterDisjointIdealBaseChange

/-! The literal original finite zero centre is the inverse image of
the finite projective zero centre of the same marks. Disjoint supports
are established on those actual projective points, so no preservation
of arbitrary intersections under nonflat inverse image is assumed. -/
namespace EPI.ActualOriginalFirstProjectiveZeroCentreGlobal
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open EPI.ActualPolynomialProjectiveBaseChange EPI.ActualOriginalFirstProjectiveZeroMarkTransport
open BiranII.SecondCenterDisjointIdealBaseChange
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w v
attribute [local instance] MvPolynomial.gradedAlgebra

variable {σ : Type w} (k : Type (max u w)) [Field k] {Y : Scheme.{max u w}}
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable (e : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k))
variable (he : e ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ k) = π)
variable {ι : Type v} [Finite ι] (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hp : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))

/-- Pairwise disjointness and actual global ideal sheaf pullback of
the same finite roster, rather than just a comparison of zero sets. -/
theorem actual_original_first_projective_zero_centre_global [IsClosedImmersion e]
    (hd : Function.Injective (fun i => p i (⊥ : PrimeSpectrum k)))
    (I : (pullback π (originalParameterProjection k)).IdealSheafData)
    (hI : I = ⨅ i, (originalSurfaceZeroRosterMark π p hp i).ker) :
    Pairwise (fun i j => Disjoint
      (((nativeOriginalFirstProjectiveZeroMark k π e he p hp i).ker).support :
        Set ↥(Proj (MvPolynomial.homogeneousSubmodule σ (Polynomial k))))
      (((nativeOriginalFirstProjectiveZeroMark k π e he p hp j).ker).support :
        Set ↥(Proj (MvPolynomial.homogeneousSubmodule σ (Polynomial k))))) ∧
      I = (⨅ i, (nativeOriginalFirstProjectiveZeroMark k π e he p hp i).ker :
        (Proj (MvPolynomial.homogeneousSubmodule σ (Polynomial k))).IdealSheafData).comap
          (nativeOriginalFirstProjectiveScalarEmbedding k π e he) := by
  let n : ι → (Spec (CommRingCat.of k) ⟶ Proj (MvPolynomial.homogeneousSubmodule σ (Polynomial k))) :=
    nativeOriginalFirstProjectiveZeroMark k π e he p hp
  let K (i : ι) := (n i).ker
  let o : ↥(Spec (CommRingCat.of k)) := (⊥ : PrimeSpectrum k)
  let _ : Subsingleton ↥(Spec (CommRingCat.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have hClosed (i : ι) : IsClosedImmersion (n i) := by
    have h : n i ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ (Polynomial k)) ≫
        originalParameterProjection k = 𝟙 (Spec (CommRingCat.of k)) := by
      rw [← Category.assoc]
      change (nativeOriginalFirstProjectiveZeroMark k π e he p hp i ≫
        Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ (Polynomial k))) ≫
          originalParameterProjection k = _
      rw [actual_original_first_projective_zero_mark_snd k π e he p hp i]
      exact original_zero_parameter_over_base k
    exact isClosedImmersion_of_comp_eq_id
      (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ (Polynomial k)) ≫
        originalParameterProjection k) (n i) h
  let _ : ∀ i, IsClosedImmersion (n i) := hClosed
  have hproj (i : ι) :
      nativePolynomialProjectiveScalarProjection σ k (Polynomial k) (n i o) = e (p i o) := by
    exact congrArg (fun f : Spec (CommRingCat.of k) ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k) => f o)
        (actual_original_first_projective_zero_mark_fst k π e he p hp i)
  have hInj : Function.Injective (fun i => n i o) := by
    intro i j hij
    apply hd
    exact e.isClosedEmbedding.injective ((hproj i).symm.trans
      ((congrArg (fun x : ↥(Proj (MvPolynomial.homogeneousSubmodule σ (Polynomial k))) =>
        nativePolynomialProjectiveScalarProjection σ k (Polynomial k) x) hij).trans (hproj j)))
  have hs (i : ι) : ((K i).support : Set ↥(Proj (MvPolynomial.homogeneousSubmodule σ (Polynomial k)))) =
      {n i o} := by
    have hr : Set.range (n i) = {n i o} := by
      ext x
      constructor
      · rintro ⟨z,rfl⟩
        exact Set.mem_singleton_iff.mpr (congrArg (n i) (Subsingleton.elim z o))
      · intro hx
        exact ⟨o,(Set.mem_singleton_iff.mp hx).symm⟩
    calc
      _ = closure (Set.range (n i)) := Scheme.Hom.support_ker _
      _ = Set.range (n i) := (n i).isClosedEmbedding.isClosed_range.closure_eq
      _ = _ := hr
  have hDisj : Pairwise (fun i j => Disjoint ((K i).support :
      Set ↥(Proj (MvPolynomial.homogeneousSubmodule σ (Polynomial k))))
        ((K j).support : Set ↥(Proj (MvPolynomial.homogeneousSubmodule σ (Polynomial k))))) := by
    intro i j hij
    rw [hs,hs]
    apply Set.disjoint_singleton_left.mpr
    intro h
    exact hij (hInj (Set.mem_singleton_iff.mp h))
  refine ⟨hDisj,?_⟩
  have hEach (i : ι) :
      (originalSurfaceZeroRosterMark π p hp i).ker =
        (K i).comap (nativeOriginalFirstProjectiveScalarEmbedding k π e he) := by
    change (originalSurfaceZeroRosterMark π p hp i).ker =
      (nativeOriginalFirstProjectiveZeroMark k π e he p hp i).ker.comap
        (nativeOriginalFirstProjectiveScalarEmbedding k π e he)
    rw [actual_original_first_projective_zero_mark_kernel k π e he p hp i]
    exact actual_original_first_zero_mark_kernel_pullback k π e he p hp i
  calc
    I = ⨅ i, (originalSurfaceZeroRosterMark π p hp i).ker := hI
    _ = ⨅ i, (K i).comap (nativeOriginalFirstProjectiveScalarEmbedding k π e he) :=
      congrArg (fun f : ι → (pullback π (originalParameterProjection k)).IdealSheafData => iInf f)
        (funext hEach)
    _ = (⨅ i, K i).comap (nativeOriginalFirstProjectiveScalarEmbedding k π e he) :=
      (disjoint_supported_ideal_iInf_comap K (nativeOriginalFirstProjectiveScalarEmbedding k π e he) hDisj).symm

end
end EPI.ActualOriginalFirstProjectiveZeroCentreGlobal
