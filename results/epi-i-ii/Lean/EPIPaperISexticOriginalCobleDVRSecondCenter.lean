import EPIPaperISexticOriginalCobleDVRWholeOldFibre
import EPIPaperISexticOriginalCobleActualStrictTransformToCurve

/-! The center of the second blowup is the same original strict Γ inside
the now identified old coefficient fibre of the actual first family. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
local notation "Dvr" => PowerSeries K
local notation "α" => (PowerSeries.constantCoeff : Dvr →+* K)
local notation "k" => Spec.map (CommRingCat.ofHom α)
local notation "p" => originalCobleDVRFirstCoefficientProjection K v
local notation "j" => originalCobleDVROldToFirst K v
local notation "S" => originalCobleDVRFirstGlued K v

def originalCobleDVRSecondCenterInclusion :
    OriginalCobleActualStrictTransform K ⟶ S :=
  originalCobleActualStrictTransformInclusion K ≫ j

def originalCobleDVRSecondCenter : (S).IdealSheafData :=
  (originalCobleDVRSecondCenterInclusion K v).ker

omit [CharZero K] [IsAlgClosed K] in
private theorem originalCobleDVRBaseClosedPoint : IsClosedImmersion k :=
  IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom α) PowerSeries.constantCoeff_surj

theorem originalCobleDVROldToFirst_isClosedImmersion : IsClosedImmersion j :=
  MorphismProperty.of_isPullback (originalCobleDVRFirst_closed_fibre K v).flip
    (originalCobleDVRBaseClosedPoint K)

theorem originalCobleDVRSecondCenter_isClosedImmersion :
    IsClosedImmersion (originalCobleDVRSecondCenterInclusion K v) := by
  let _ : IsClosedImmersion j := originalCobleDVROldToFirst_isClosedImmersion K v
  change IsClosedImmersion ((originalCobleStrictTransformIdeal K).subschemeι ≫ j)
  infer_instance

theorem originalCobleDVRSecondCenter_kernel_eq :
    originalCobleDVRSecondCenter K v = (originalCobleStrictTransformIdeal K).map j := by
  unfold originalCobleDVRSecondCenter originalCobleDVRSecondCenterInclusion
  rw [Scheme.Hom.ker_comp, originalCobleActualStrictTransformInclusion,
    Scheme.IdealSheafData.ker_subschemeι]

omit [CharZero K] [IsAlgClosed K] in
private theorem coefficientClosedPoint_ker :
    (k).ker =
      Scheme.IdealSheafData.ofIdealTop
        ((Ideal.span (Set.singleton (PowerSeries.X : Dvr))).map
          (Scheme.ΓSpecIso (CommRingCat.of Dvr)).inv.hom) := by
  have hh : RingHom.ker α = Ideal.span (Set.singleton (PowerSeries.X : Dvr)) := by
    apply Ideal.ext
    intro x
    have hs : x ∈ Ideal.span ({(PowerSeries.X : Dvr)} : Set Dvr) ↔
        (PowerSeries.X : Dvr) ∣ x := Ideal.mem_span_singleton
    exact RingHom.mem_ker.trans ((PowerSeries.X_dvd_iff (φ := x)).symm.trans hs.symm)
  exact (Scheme.Hom.ker_Spec_map (CommRingCat.ofHom α)).trans
    (congrArg (fun I : Ideal Dvr => Scheme.IdealSheafData.ofIdealTop
      (I.map (Scheme.ΓSpecIso (CommRingCat.of Dvr)).inv.hom)) hh)

theorem originalCobleDVROldFibre_ker_is_tau_pullback :
    (j).ker = (Scheme.IdealSheafData.ofIdealTop
      ((Ideal.span (Set.singleton (PowerSeries.X : Dvr))).map
        (Scheme.ΓSpecIso (CommRingCat.of Dvr)).inv.hom)).comap p := by
  let _ : IsClosedImmersion k := originalCobleDVRBaseClosedPoint K
  let e : OriginalCobleGluedOldArm K ≅ pullback p k :=
    (originalCobleDVRFirst_closed_fibre K v).isoPullback
  have h : e.hom ≫ pullback.fst p k = j :=
    (originalCobleDVRFirst_closed_fibre K v).isoPullback_hom_fst
  calc
    _ = (e.hom ≫ pullback.fst p k).ker :=
      congrArg (fun f : OriginalCobleGluedOldArm K ⟶ S => f.ker) h.symm
    _ = (pullback.fst p k).ker := Scheme.Hom.ker_comp_of_isIso e.hom _
    _ = (k).ker.comap p := Scheme.IdealSheafData.ker_fst_of_isClosedImmersion k p
    _ = _ := congrArg (fun I => I.comap p) (coefficientClosedPoint_ker K)

theorem originalCobleDVRSecondCenter_contains_tau :
    (Scheme.IdealSheafData.ofIdealTop
      ((Ideal.span (Set.singleton (PowerSeries.X : Dvr))).map
        (Scheme.ΓSpecIso (CommRingCat.of Dvr)).inv.hom)).comap p ≤
      originalCobleDVRSecondCenter K v := by
  rw [← originalCobleDVROldFibre_ker_is_tau_pullback K v]
  exact Scheme.Hom.le_ker_comp (originalCobleActualStrictTransformInclusion K) j

end EPIPaperISexticProj.E0AlgebraicSpecialization
