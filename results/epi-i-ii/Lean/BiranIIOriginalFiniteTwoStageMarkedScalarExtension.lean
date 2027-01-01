import BiranIIOriginalPlaneMarkedFieldBaseChange
import EPINativeMarkedBlowupFieldBaseChange
import BiranIIOriginalFiniteTwoStageEulerGeometry
import EPIActualPolynomialProjectiveBaseChange

/-! The literal original two-stage marked plane under scalar
extension. The first marks are exactly the original affine labels
mapped to the new field; the second marks are the unique actual
Cartesian lifts on that same first blowup. Both native blowups
are Cartesian and every labelled total exceptional ideal is
pulled back with its own original index. -/
namespace BiranII.OriginalFiniteTwoStageMarkedScalarExtension
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover
open EPIPaperI.CriticalOriginalProjectivePlaneProper EPIPaperI.OriginalLabelledPointDisjointness
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalSelectedPivot BiranII.OriginalFiniteTwoStageEulerGeometry
open EPI.ActualPolynomialProjectiveBaseChange EPI.NativeMarkedBlowupFieldBaseChange
open BiranII.OriginalPlaneMarkedFieldBaseChange BiranII.JointOrdinary
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v w
variable {k L : Type u} [Field k] [Field L] [Algebra k L] [CharZero k]
  {ι : Type v} [Fintype ι] {ρ : Type w} [Fintype ρ]
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_original_two_stage_marked_scalar_extension
    (p : ι → k × k) (hp : Function.Injective p)
    (q : ρ → (Spec (CommRingCat.of k) ⟶ (originalFiniteProjectiveCenter p).blowup))
    (hq : ∀ b, q b ≫ originalGlobalFirstGround p = 𝟙 _)
    (hDistinct : Function.Injective (fun b => q b (⊥ : PrimeSpectrum k))) :
    let p' : ι → L × L := fun i => (algebraMap k L (p i).1,algebraMap k L (p i).2)
    let I := originalFiniteProjectiveCenter p
    let I' := originalFiniteProjectiveCenter p'
    let e := nativePolynomialProjectiveScalarProjection (Fin 3) k L
    let a := Spec.map (CommRingCat.ofHom (algebraMap k L))
    Function.Injective p' ∧
    ∃ hI : I' = I.comap e,
      let b := I.blowupMapOfEq hI
      IsPullback I'.blowupToBase b e I.blowupToBase ∧
      IsPullback b (originalGlobalFirstGround p') (originalGlobalFirstGround p) a ∧
      ∃ q' : ρ → (Spec (CommRingCat.of L) ⟶ I'.blowup),
        (∀ i, IsPullback (q' i) a b (q i) ∧ q' i ≫ originalGlobalFirstGround p' = 𝟙 _ ∧
          (q' i).ker = (q i).ker.comap b) ∧
        Function.Injective (fun i => q' i (⊥ : PrimeSpectrum L)) ∧
        let J : I.blowup.IdealSheafData := ⨅ i, (q i).ker
        let J' : I'.blowup.IdealSheafData := ⨅ i, (q' i).ker
        ∃ hJ : J' = J.comap b,
          let c := J.blowupMapOfEq hJ
          IsPullback J'.blowupToBase c b J.blowupToBase ∧
          IsPullback c (J'.blowupToBase ≫ originalGlobalFirstGround p')
            (J.blowupToBase ≫ originalGlobalFirstGround p) a ∧
          (∀ i, (((originalPointX₀ (p i).1 (p i).2).ker.comap I.blowupToBase).comap
            J.blowupToBase).comap c =
            ((originalPointX₀ (p' i).1 (p' i).2).ker.comap I'.blowupToBase).comap
              J'.blowupToBase) ∧
          (∀ i, ((q i).ker.comap J.blowupToBase).comap c =
            (q' i).ker.comap J'.blowupToBase) := by
  classical
  intro p' I I' e a
  have hp' : Function.Injective p' := by
    intro i j h
    apply hp
    exact Prod.ext ((algebraMap k L).injective (congrArg Prod.fst h))
      ((algebraMap k L).injective (congrArg Prod.snd h))
  let π := Proj.toSpecCoeff (grade k)
  let π' := Proj.toSpecCoeff (grade L)
  let m (i : ι) := originalPointX₀ (p i).1 (p i).2
  let m' (i : ι) := originalPointX₀ (p' i).1 (p' i).2
  let _ : IsProper π := original_projective_plane_to_coefficient_isProper k
  let _ : IsSeparated π := inferInstance
  have H : IsPullback e π' π a :=
    actual_native_polynomial_projective_scalar_cartesian (Fin 3) k L
  have hm (i : ι) : m i ≫ π = 𝟙 _ := originalPointX₀_over_coefficients (p i).1 (p i).2
  have hm' (i : ι) : m' i ≫ π' = 𝟙 _ :=
    originalPointX₀_over_coefficients (p' i).1 (p' i).2
  have hmd : Function.Injective (fun i => m i (⊥ : PrimeSpectrum k)) := by
    intro i j h
    exact hp (original_point_eq_forces_coordinates (p i).1 (p i).2 (p j).1 (p j).2
      (⊥ : PrimeSpectrum k) (⊥ : PrimeSpectrum k) h)
  obtain ⟨r,hr,_,hR,_,_,_⟩ := actual_native_marked_blowup_field_basechange π π' e H m hm hmd
  have hLabel (i : ι) : r i = m' i := by
    apply H.hom_ext
    · exact (hr i).1.w.trans
        (actual_original_pointXzero_scalar_projection k L (p i).1 (p i).2).symm
    · exact (hr i).2.1.trans (hm' i).symm
  have hI : I' = I.comap e := by
    change (⨅ i, (m' i).ker : (originalPlane L).IdealSheafData) = _
    calc
      _ = ⨅ i, (r i).ker := congrArg iInf (funext fun i =>
        congrArg (fun t : Spec (CommRingCat.of L) ⟶ originalPlane L => t.ker) (hLabel i).symm)
      _ = _ := hR
  have hKer (i : ι) : (m' i).ker = (m i).ker.comap e :=
    (congrArg (fun t : Spec (CommRingCat.of L) ⟶ originalPlane L => t.ker) (hLabel i)).symm.trans
      (hr i).2.2
  have hFlatA : Flat a := BiranII.FiniteSchematicUnionClosedAmbient.coefficient_field_specMap_flat (CommRingCat.of L)
    (CommRingCat.ofHom (algebraMap k L))
  let _ : Flat e := MorphismProperty.of_isPullback (P := @Flat) H.flip hFlatA
  let b := I.blowupMapOfEq hI
  have HB : IsPullback I'.blowupToBase b e I.blowupToBase :=
    I.isPullback_blowupMapOfEq_of_flat hI
  have HY : IsPullback b (originalGlobalFirstGround p') (originalGlobalFirstGround p) a :=
    HB.flip.paste_vert H
  have hOld (i : ι) : ((m i).ker.comap I.blowupToBase).comap b =
      (m' i).ker.comap I'.blowupToBase := by
    rw [← comap_comp,I.blowupMapOfEq_blowupToBase hI,comap_comp,← hKer i]
  let _ : IsProper (originalGlobalFirstGround p) := (actual_original_finite_first_geometry p hp).2.1
  let _ : IsSeparated (originalGlobalFirstGround p) := inferInstance
  obtain ⟨q',hQ,hQDistinct,hJ,HJ,HX,hSecond⟩ :=
    actual_native_marked_blowup_field_basechange (originalGlobalFirstGround p)
      (originalGlobalFirstGround p') b HY q hq hDistinct
  let J : I.blowup.IdealSheafData := ⨅ i, (q i).ker
  let J' : I'.blowup.IdealSheafData := ⨅ i, (q' i).ker
  let c := J.blowupMapOfEq hJ
  refine ⟨hp',hI,HB,HY,q',hQ,hQDistinct,hJ,HJ,HX,?_,hSecond⟩
  intro i
  change (((m i).ker.comap I.blowupToBase).comap J.blowupToBase).comap c =
    ((m' i).ker.comap I'.blowupToBase).comap J'.blowupToBase
  let T := (m i).ker.comap I.blowupToBase
  calc
    _ = T.comap (c ≫ J.blowupToBase) :=
      (comap_comp T c J.blowupToBase).symm
    _ = T.comap (J'.blowupToBase ≫ b) := congrArg T.comap HJ.w.symm
    _ = (T.comap b).comap J'.blowupToBase := comap_comp T J'.blowupToBase b
    _ = _ := congrArg (fun A : I'.blowup.IdealSheafData => A.comap J'.blowupToBase) (hOld i)

end
end BiranII.OriginalFiniteTwoStageMarkedScalarExtension
