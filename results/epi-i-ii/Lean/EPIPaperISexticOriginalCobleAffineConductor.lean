import EPIPaperISexticOriginalANormalizationSupport
import EPIPaperISexticOriginalCobleReesAffinePuncture

/-! The original reduced plane center pulls back, on the actual Y₀
coordinate ring, to the conductor of the same affine normalization.
The comparison is between full ideals, not merely their supports. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open AlgebraicGeometry CategoryTheory
open EPIPaperI.ActualPlaneChartZero
open EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark (pointEval)
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.A743
open scoped AlgebraicGeometry OriginalANormalizationActions
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

abbrev originalCobleAffineConductor : Ideal (AffineImageRing K) :=
  Module.annihilator (AffineImageRing K) (OriginalANormalizationCokernelR K)

abbrev originalCobleAffinePlaneQuotient : Poly₂ K →+* AffineImageRing K :=
  Ideal.Quotient.mk (affineImageIdeal K)

omit [CharZero K] [IsAlgClosed K] in
theorem originalCobleAffineConductor_mem_iff (a : AffineImageRing K) :
    a ∈ originalCobleAffineConductor K ↔
      ∀ b : SrcA K, ∃ z : AffineImageRing K,
        actualImageFactorRing K z = actualImageFactorRing K a * b := by
  let N := originalANormalizationRangeR K
  change a ∈ Module.annihilator (AffineImageRing K) (OriginalANormalizationCokernelR K) ↔ _
  rw [Module.mem_annihilator]
  constructor
  · intro h b
    have hq : N.mkQ (a • b) = 0 := (N.mkQ.map_smul a b).trans (h (N.mkQ b))
    have hr : a • b ∈ N := (Submodule.Quotient.mk_eq_zero N).mp hq
    exact LinearMap.mem_range.mp hr
  · intro h q
    obtain ⟨b,rfl⟩ := N.mkQ_surjective q
    obtain ⟨z,hz⟩ := h b
    have hr : a • b ∈ N := LinearMap.mem_range.mpr ⟨z,hz⟩
    exact (N.mkQ.map_smul a b).symm.trans ((Submodule.Quotient.mk_eq_zero N).mpr hr)

theorem originalCobleMarkedResidue_comp_affinePlaneQuotient (i : ActualE0PairIndex) :
    (originalAMarkedResidue K i).comp (originalCobleAffinePlaneQuotient K) =
      (pointEval (originalCobleMarkedPlaneCoordinate K i 0)
        (originalCobleMarkedPlaneCoordinate K i 1)).toRingHom := by
  let q := originalCobleAffinePlaneQuotient K
  let a := originalCobleMarkedPlaneCoordinate K i 0
  let b := originalCobleMarkedPlaneCoordinate K i 1
  let S := originalAMarkedResidue K i
  apply MvPolynomial.ringHom_ext
  · intro t
    change S (q (MvPolynomial.C t)) = MvPolynomial.aeval (fun j : Fin 2 => if j = 0 then a else b) (MvPolynomial.C t)
    have hq : q (MvPolynomial.C t) = algebraMap K (AffineImageRing K) t := rfl
    exact (congrArg S hq).trans
      ((actualAffineImageParamRead_scalar K _ _ t).trans (MvPolynomial.aeval_C _ t).symm)
  · intro j
    change S (q (MvPolynomial.X j)) = MvPolynomial.aeval (fun j : Fin 2 => if j = 0 then a else b) (MvPolynomial.X j)
    have hCoord : (if j = 0 then a else b) = originalCobleMarkedPlaneCoordinate K i j := by
      rcases (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) j with rfl | rfl <;> rfl
    have hX : S (q (MvPolynomial.X j)) = originalCobleMarkedPlaneCoordinate K i j := rfl
    let v : Fin 2 → K := fun k => if k = 0 then a else b
    let e : Poly₂ K →ₐ[K] K := MvPolynomial.aeval v
    have hev : e (MvPolynomial.X j) = v j := by simp only [e, MvPolynomial.aeval_X]
    exact hX.trans (hCoord.symm.trans hev.symm)

theorem originalCobleAffineConductor_comap :
    (originalCobleAffineConductor K).comap (originalCobleAffinePlaneQuotient K) =
      OriginalCobleOldCoordinateCenter K := by
  let q := originalCobleAffinePlaneQuotient K
  let e := originalCobleFinTenOrder
  let p (k : Fin 10) := (originalCobleOldRosterA K k, originalCobleOldRosterB K k)
  ext x
  have hOne (i : ActualE0PairIndex) :
      q x ∈ (imagePoint K i).asIdeal ↔
        x ∈ EPIOneMarkedRees.markedIdeal (originalCobleMarkedPlaneCoordinate K i 0,
          originalCobleMarkedPlaneCoordinate K i 1) := by
    rw [← originalAMarkedResidue_ker K i]
    change x ∈ RingHom.ker ((originalAMarkedResidue K i).comp q) ↔ _
    rw [originalCobleMarkedResidue_comp_affinePlaneQuotient,originalPointEval_ker_eq_markedIdeal]
  change q x ∈ Module.annihilator (AffineImageRing K) (OriginalANormalizationCokernelR K) ↔
    x ∈ ⨅ k, EPIOneMarkedRees.markedIdeal (p k)
  rw [originalANormalizationAnn,Submodule.mem_finsetInf,Ideal.mem_iInf]
  constructor
  · intro h k
    exact (hOne (e k)).mp (h (e k) (Finset.mem_univ _))
  · intro h i _
    apply (hOne i).mpr
    have hm := h (e.symm i)
    change x ∈ EPIOneMarkedRees.markedIdeal (originalCobleMarkedPlaneCoordinate K (e (e.symm i)) 0,
      originalCobleMarkedPlaneCoordinate K (e (e.symm i)) 1) at hm
    exact (congrArg (fun j : ActualE0PairIndex => x ∈ EPIOneMarkedRees.markedIdeal
      (originalCobleMarkedPlaneCoordinate K j 0, originalCobleMarkedPlaneCoordinate K j 1))
      (e.apply_symm_apply i)).mp hm

theorem originalCobleAffineConductor_eq_planeCenter_map :
    (OriginalCobleOldCoordinateCenter K).map (originalCobleAffinePlaneQuotient K) =
      originalCobleAffineConductor K := by
  let q := originalCobleAffinePlaneQuotient K
  rw [← originalCobleAffineConductor_comap K]
  exact Ideal.map_comap_of_surjective q Ideal.Quotient.mk_surjective (originalCobleAffineConductor K)

theorem originalCobleAffineConductor_eq_schemeCenter_readback :
    ((((originalCobleOldCenterIdeal K).comap (parameterization K)).ideal
        ⟨⊤, isAffineOpen_top (affinePlane K)⟩).comap
      (Scheme.ΓSpecIso (CommRingCat.of (Poly₂ K))).inv.hom).map
        (originalCobleAffinePlaneQuotient K) = originalCobleAffineConductor K := by
  have h :
      (((originalCobleOldCenterIdeal K).comap (parameterization K)).ideal
        ⟨⊤, isAffineOpen_top (affinePlane K)⟩).comap
          (Scheme.ΓSpecIso (CommRingCat.of (Poly₂ K))).inv.hom =
        OriginalCobleOldCoordinateCenter K :=
    originalTen_centerIdeal_X₀_eq_A743 (originalCobleOldRosterA K) (originalCobleOldRosterB K)
      (originalCobleOldCenterIdeal K) rfl
  exact (congrArg (fun J : Ideal (Poly₂ K) => J.map (originalCobleAffinePlaneQuotient K)) h).trans
    (originalCobleAffineConductor_eq_planeCenter_map K)

end EPIPaperISexticProj.E0AlgebraicSpecialization
