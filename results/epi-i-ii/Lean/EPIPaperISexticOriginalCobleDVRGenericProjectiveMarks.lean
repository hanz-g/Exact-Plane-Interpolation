import EPIPaperISexticOriginalCobleDVRGenericPlaneXzero
import EPIActualPrincipalGenericFibre
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap

/-! All ten literal original generic marked projective points, in the
same X₀ chart and same order, and exact pullback of the original
intersection ideal, not merely its reduced support. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EPIPaperI.CriticalActualRelativeTenMarkCenter (Plane)
open EPIPaperI.OriginalMarkedHasseLattice (mapArcMarks)
open EPIOneMarkedRees Scheme.IdealSheafData
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K]
private abbrev R := PowerSeries K
private abbrev L := FractionRing (R K)
private abbrev P := MvPolynomial (Fin 2) (L K)
private abbrev f : R K →+* L K := algebraMap _ _
private abbrev p := originalCobleDVRGenericPlaneToDVR K
private abbrev k := Spec.map (CommRingCat.ofHom (f K))
private abbrev c := Proj.toSpecCoeff (R := R K) (originalCobleDVRPlaneGrading K)
private abbrev cη := Proj.toSpecCoeff (R := L K) (MvPolynomial.homogeneousSubmodule (Fin 3) (L K))
private abbrev m := Spec.map (CommRingCat.ofHom (originalCobleDVRGenericAffineCoefficient K))
private abbrev a := originalCobleDVRPlaneParameterization K
private abbrev aη := originalCobleDVRGenericPlaneParameterization K

theorem originalCobleDVRGenericPlaneToDVR_isOpenImmersion :
    IsOpenImmersion (p K) := by
  let _ : IsLocalization.Away (PowerSeries.X : R K) (L K) :=
    EPI.ActualPrincipalGenericFibre.powerSeries_fractionRing_isAway_X K
  let _ : IsOpenImmersion (k K) := IsOpenImmersion.of_isLocalization (PowerSeries.X : R K)
  let H := originalCobleDVRGenericPlane_cartesian K
  let e := H.isoPullback
  let _ : IsIso e.hom := e.isIso_hom
  have he : e.hom≫pullback.fst (c K) (k K)=p K := H.isoPullback_hom_fst
  exact (congrArg (fun g => IsOpenImmersion g) he).mp
    (IsOpenImmersion.comp e.hom (pullback.fst (c K) (k K)))

variable [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
abbrev originalCobleDVRGenericGraphEval (i : Fin 10) : P K →+* L K :=
  MvPolynomial.eval (markCoordinate (originalCobleDVRGenericMarks K v i))
abbrev originalCobleDVRGenericMarkGraph (i : Fin 10) :
    Spec (CommRingCat.of (L K)) ⟶ Spec (CommRingCat.of (P K)) :=
  Spec.map (CommRingCat.ofHom (originalCobleDVRGenericGraphEval K v i))
abbrev originalCobleDVRGenericProjectiveMark (i : Fin 10) :
    Spec (CommRingCat.of (L K)) ⟶ OriginalCobleDVRGenericPlane K :=
  originalCobleDVRGenericMarkGraph K v i≫aη K

private theorem genericGraph_eval_compat (i : Fin 10) :
    (originalCobleDVRGenericGraphEval K v i).comp (originalCobleDVRGenericAffineCoefficient K) =
      (f K).comp (originalCobleDVRGraphEval K v i) := by
  let q := originalCobleDVRMarkedArc K v i
  change (MvPolynomial.eval (markCoordinate (mapArcMarks (f K) (originalCobleDVRMarkedArc K v) i))).comp
      (MvPolynomial.map (f K)) = (f K).comp (MvPolynomial.eval (markCoordinate q))
  apply MvPolynomial.ringHom_ext
  · intro x
    simp only [RingHom.comp_apply,MvPolynomial.map_C,MvPolynomial.eval_C]
  · intro j
    simp only [RingHom.comp_apply,MvPolynomial.map_X,MvPolynomial.eval_X]
    refine Fin.cases ?_ (fun a => ?_) j
    · rfl
    · rfl

theorem originalCobleDVRGenericMarkGraph_over_DVR (i : Fin 10) :
    originalCobleDVRGenericMarkGraph K v i≫m K =
      k K≫originalCobleDVRMarkGraph K v i := by
  change Spec.map (CommRingCat.ofHom (originalCobleDVRGenericGraphEval K v i))≫
      Spec.map (CommRingCat.ofHom (originalCobleDVRGenericAffineCoefficient K)) =
    Spec.map (CommRingCat.ofHom (f K))≫Spec.map (CommRingCat.ofHom (originalCobleDVRGraphEval K v i))
  rw [← Spec.map_comp,← Spec.map_comp,← CommRingCat.ofHom_comp,← CommRingCat.ofHom_comp]
  exact congrArg (fun d : Plane K →+* L K => Spec.map (CommRingCat.ofHom d)) (genericGraph_eval_compat K v i)

theorem originalCobleDVRGenericProjectiveMark_is_section (i : Fin 10) :
    originalCobleDVRGenericProjectiveMark K v i≫cη K=𝟙 _ := by
  change (originalCobleDVRGenericMarkGraph K v i≫aη K)≫cη K=𝟙 _
  rw [Category.assoc, originalCobleDVRGenericPlaneParameterization_over_field K]
  change Spec.map (CommRingCat.ofHom (originalCobleDVRGenericGraphEval K v i))≫
    Spec.map (CommRingCat.ofHom (MvPolynomial.C : L K →+* P K)) = 𝟙 _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  change Spec.map (CommRingCat.ofHom
    ((originalCobleDVRGenericGraphEval K v i).comp (MvPolynomial.C : L K →+* P K))) = 𝟙 _
  have h : (originalCobleDVRGenericGraphEval K v i).comp (MvPolynomial.C : L K →+* P K) =
      RingHom.id (L K) := by
    apply RingHom.ext
    intro x
    change MvPolynomial.eval (markCoordinate (originalCobleDVRGenericMarks K v i))
      (MvPolynomial.C x) = x
    exact MvPolynomial.eval_C x
  rw [h]
  exact Spec.map_id _

theorem originalCobleDVRGenericProjectiveMark_over_DVR (i : Fin 10) :
    originalCobleDVRGenericProjectiveMark K v i≫p K =
      k K≫originalCobleDVRProjectiveMark K v i := by
  change (originalCobleDVRGenericMarkGraph K v i≫aη K)≫p K =
    k K≫(originalCobleDVRMarkGraph K v i≫a K)
  rw [Category.assoc,originalCobleDVRGenericPlaneParameterization_over_DVR K,
    ← Category.assoc,originalCobleDVRGenericMarkGraph_over_DVR K v i,Category.assoc]

theorem originalCobleDVRGenericProjectiveMark_cartesian (i : Fin 10) :
    IsPullback (originalCobleDVRGenericProjectiveMark K v i) (k K)
      (p K) (originalCobleDVRProjectiveMark K v i) := by
  let e := originalCobleDVRGenericProjectiveMark K v i
  let d := originalCobleDVRProjectiveMark K v i
  have hOuter : IsPullback (k K) (e≫cη K) (d≫c K) (k K) := by
    rw [originalCobleDVRGenericProjectiveMark_is_section K v i,
      originalCobleDVRProjectiveMark_is_section K v i]
    exact IsPullback.of_vert_isIso ⟨(Category.comp_id (k K)).trans (Category.id_comp (k K)).symm⟩
  exact (hOuter.of_bot (originalCobleDVRGenericProjectiveMark_over_DVR K v i).symm
    (originalCobleDVRGenericPlane_cartesian K)).flip

abbrev originalCobleDVRGenericProjectiveCenter : (OriginalCobleDVRGenericPlane K).IdealSheafData :=
  ⨅ i : Fin 10, (originalCobleDVRGenericProjectiveMark K v i).ker

theorem originalCobleDVRGenericProjectiveCenter_exact :
    (originalCobleDVRProjectiveCenter K v).comap (p K) =
      originalCobleDVRGenericProjectiveCenter K v := by
  classical
  let _ : IsOpenImmersion (p K) := originalCobleDVRGenericPlaneToDVR_isOpenImmersion K
  let B : Fin 10 → (originalCobleDVRPlane K).IdealSheafData :=
    fun i => (originalCobleDVRProjectiveMark K v i).ker
  let D : Fin 10 → (OriginalCobleDVRGenericPlane K).IdealSheafData :=
    fun i => (originalCobleDVRGenericProjectiveMark K v i).ker
  have hMap (i : Fin 10) : (B i).comap (p K)=D i := by
    let _ : IsClosedImmersion (originalCobleDVRProjectiveMark K v i) :=
      originalCobleDVRProjectiveMark_isClosedImmersion K v i
    change (originalCobleDVRProjectiveMark K v i).ker.comap (p K)=
      (originalCobleDVRGenericProjectiveMark K v i).ker
    ext U : 2
    rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
    exact (Scheme.ker_ideal_of_isPullback_of_isOpenImmersion
      (originalCobleDVRProjectiveMark K v i) (originalCobleDVRGenericProjectiveMark K v i)
      (k K) (p K) (originalCobleDVRGenericProjectiveMark_cartesian K v i) U).symm
  have hFin (s : Finset (Fin 10)) : (s.inf B).comap (p K)=s.inf D := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.inf_empty,comap_top,Finset.inf_empty]
    | insert i s _ ih =>
      rw [Finset.inf_insert,comap_inf_of_isOpenImmersion,ih,hMap i,Finset.inf_insert]
  have hB : Finset.univ.inf B=iInf B :=
    le_antisymm (le_iInf fun i => Finset.inf_le (f := B) (Finset.mem_univ i))
      (Finset.le_inf fun i _ => iInf_le B i)
  have hD : Finset.univ.inf D=iInf D :=
    le_antisymm (le_iInf fun i => Finset.inf_le (f := D) (Finset.mem_univ i))
      (Finset.le_inf fun i _ => iInf_le D i)
  change (iInf B).comap (p K)=iInf D
  exact (congrArg (fun I : (originalCobleDVRPlane K).IdealSheafData => I.comap (p K)) hB.symm).trans
    ((hFin Finset.univ).trans hD)

end EPIPaperISexticProj.E0AlgebraicSpecialization
