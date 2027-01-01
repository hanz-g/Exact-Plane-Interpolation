import EPIPaperISexticOriginalCobleDVRSecondWNativeOverlapRatioElementData
import EPIActualAffineOpenPullbackCoordinateProjectionTriangle

/-! On the same actual original W overlap, a genuine local projection
with the literal native chart ratio reads the fixed ratio element's
closed value. This is independent of which physical Euler pair
supplies the local projection, so the finite and reciprocal chart
branches reuse the same true quotient argument. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.CobleSecondBlowupChart EPI.ActualAffineOpenPullbackCoefficient
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K v
private abbrev I (U : (Y K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev P (U : (Y K v).affineOpens) (t : actualReesIndex (I K v U)) :=
  CommRingCat.of (nativeExceptionalChartRing (I K v U) t)
private abbrev Q (U : (Y K v).affineOpens) (t s : actualReesIndex (I K v U)) :=
  CommRingCat.of (reesOverlap (I K v U) t s ⧸ nativeExceptionalOverlapIdeal (I K v U) t s)
private abbrev j := originalCobleDVRSecondGlobalAmbientNativeOverlap
private abbrev w := originalCobleDVRSecondWNativeOverlapToW
private abbrev f := originalCobleDVRSecondGlobalWToSecond
private abbrev T (U : (Y K v).affineOpens) (t s : actualReesIndex (I K v U)) :=
  f K v ⁻¹ᵁ originalCobleDVRSecondGlobalAmbientNativeOverlapOpen K v U t s
private abbrev φ (U : (Y K v).affineOpens) (t s : actualReesIndex (I K v U)) :
    P K v U t ⟶ Q K v U t s := CommRingCat.ofHom (nativeExceptionalOverlapLeft (I K v U) t s)
attribute [local instance] originalCobleDVRSecondGlobalAmbientNativeOverlap_isOpenImmersion

theorem original_Coble_W_native_overlap_local_projection_contained
    (U : (Y K v).affineOpens) (t s : actualReesIndex (I K v U))
    (p_z : W K v ⟶ Proj (grade K)) (e : Spec (P K v U t) ⟶ Proj (grade K))
    (hArrow : w K v U t s ≫ p_z = Spec.map (φ K v U t s) ≫ e)
    (B : (Proj (grade K)).Opens) (hB : ⊤ ≤ e ⁻¹ᵁ B) :
    T K v U t s ≤ p_z ⁻¹ᵁ B := by
  let q := Spec.map (φ K v U t s)
  have hQ : ⊤ ≤ (q ≫ e) ⁻¹ᵁ B := q.preimage_top.ge.trans (q.preimage_mono hB)
  have hW : ⊤ ≤ (w K v U t s ≫ p_z) ⁻¹ᵁ B :=
    hQ.trans (congrArg (fun a : Spec (Q K v U t s) ⟶ Proj (grade K) => a ⁻¹ᵁ B) hArrow).ge
  exact actual_affine_pullback_projection_containment (j K v U t s) (w K v U t s) (f K v)
    (originalCobleDVRSecondWNativeOverlapQuotientMap K v U t s)
    (originalCobleWNativeOverlapCoordinateData K v U t s) p_z B hW

theorem original_Coble_W_native_ratio_element_reads_same_local_projected_ratio
    (U : (Y K v).affineOpens) (t s : actualReesIndex (I K v U))
    (p_z : W K v ⟶ Proj (grade K)) (e : Spec (P K v U t) ⟶ Proj (grade K))
    (hArrow : w K v U t s ≫ p_z = Spec.map (φ K v U t s) ≫ e)
    (B : (Proj (grade K)).Opens) (hB : ⊤ ≤ e ⁻¹ᵁ B)
    (b : Γ(Proj (grade K),B))
    (hb : (Scheme.ΓSpecIso (P K v U t)).hom (e.appLE B ⊤ hB b) =
      nativeExceptionalChartQuotient (I K v U) t (reesChartRatio (I K v U) t s)) :
    let hT := original_Coble_W_native_overlap_local_projection_contained K v U t s p_z e hArrow B hB
    let D := originalCobleWNativeOverlapRatioElementData K v U t s
    D.closed = (T K v U t s).topIso.inv (p_z.appLE B (T K v U t s) hT b) := by
  let J := I K v U
  let V := T K v U t s
  let hT := original_Coble_W_native_overlap_local_projection_contained K v U t s p_z e hArrow B hB
  let C := originalCobleWNativeOverlapCoordinateData K v U t s
  let D := originalCobleWNativeOverlapRatioElementData K v U t s
  let read := originalCobleWNativeOverlapRead K v U t s
  let k := originalCobleDVRSecondWNativeOverlapQuotientMap K v U t s
  let l := φ K v U t s
  have hMap := actual_affine_pullback_projected_map_triangle (j K v U t s) (w K v U t s) (f K v)
    k C p_z e l hArrow B hB hT
  have hRaw : l (nativeExceptionalChartQuotient J t (reesChartRatio J t s)) =
      nativeExceptionalOverlapRatio J t s := by
    change nativeExceptionalOverlapLeft J t s (nativeExceptionalChartQuotient J t (reesChartRatio J t s)) = _
    unfold nativeExceptionalOverlapLeft nativeExceptionalChartQuotient nativeExceptionalOverlapRatio
    rw [Ideal.quotientMap_mk]
  have hRead : read (V.topIso.inv (p_z.appLE B V hT b)) = nativeExceptionalOverlapRatio J t s :=
    (ConcreteCategory.congr_hom hMap b).trans ((congrArg l.hom hb).trans hRaw)
  have hInj : Function.Injective read.hom :=
    C.read_injective (j K v U t s) (w K v U t s) (f K v) k
  exact hInj (D.read_eq.trans hRead.symm)

end EPIPaperISexticProj.E0AlgebraicSpecialization
