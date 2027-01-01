import EPIPaperISexticOriginalCobleDVRGenericProjectiveMarks
import EPIPaperICriticalProjectiveX0WeightFrame

/-! The lifted generic X₀ arrow is precisely the native degree-zero
dehomogenization arrow on the original polynomial Proj. In particular
each actual generic point is the literal affine evaluation [1:a:b],
of the same DVR arc after the true fraction map. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalActualRelativeTenMarkCenter (Plane)
open EPIPaperI.OriginalMarkedHasseLattice (mapArcMarks)
open EPIOneMarkedRees
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K]
private abbrev R := PowerSeries K
private abbrev L := FractionRing (R K)
private abbrev P (R : Type u) [CommRing R] := MvPolynomial (Fin 2) R
private abbrev A (R : Type u) [CommRing R] := MvPolynomial (Fin 3) R
private abbrev G (R : Type u) [CommRing R] := MvPolynomial.homogeneousSubmodule (Fin 3) R
private abbrev f : R K →+* L K := algebraMap _ _
private abbrev F := originalCobleDVRGenericPlaneGradedMap K

private theorem dvrDehom_eval :
    (TauCeti.dehomogenize (R := R K) (0 : Fin 3)).toRingHom =
      MvPolynomial.eval₂Hom MvPolynomial.C
        (Fin.cases (1 : P (R K)) (fun i : Fin 2 => MvPolynomial.X i)) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    change TauCeti.dehomogenize (R := R K) (0 : Fin 3) (MvPolynomial.C r) =
      MvPolynomial.eval₂Hom MvPolynomial.C
        (Fin.cases (1 : P (R K)) (fun i : Fin 2 => MvPolynomial.X i)) (MvPolynomial.C r)
    exact ((TauCeti.dehomogenize (R := R K) (0 : Fin 3)).commutes r).trans
      (MvPolynomial.eval₂Hom_C _ _ _).symm
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change TauCeti.dehomogenize (R := R K) (0 : Fin 3) (MvPolynomial.X 0) =
        MvPolynomial.eval₂Hom MvPolynomial.C
          (Fin.cases (1 : P (R K)) (fun k : Fin 2 => MvPolynomial.X k)) (MvPolynomial.X 0)
      rw [TauCeti.dehomogenize_X,Fin.insertNth_apply_same,MvPolynomial.eval₂Hom_X']; rfl
    · change TauCeti.dehomogenize (R := R K) (0 : Fin 3) (MvPolynomial.X j.succ) =
        MvPolynomial.eval₂Hom MvPolynomial.C
          (Fin.cases (1 : P (R K)) (fun k : Fin 2 => MvPolynomial.X k)) (MvPolynomial.X j.succ)
      rw [TauCeti.dehomogenize_X, ← Fin.succAbove_zero_apply,
        Fin.insertNth_apply_succAbove,MvPolynomial.eval₂Hom_X']; rfl

private theorem liftCongr {T B : Type u} [CommRing T] [CommRing B] {s : A T}
    {f g : A T →+* B} (h : f=g) (hf : IsUnit (f s)) (hg : IsUnit (g s)) :
    Away.lift (G T) f hf = Away.lift (G T) g hg := by
  subst g
  rfl

private theorem dvr_native_dehom_eq :
    xZeroDehom (R K)=originalCobleDVRPlaneDehom K := by
  change Away.lift (G (R K)) (TauCeti.dehomogenize (R := R K) (0 : Fin 3)).toRingHom _ =
    Away.lift (G (R K)) (MvPolynomial.eval₂Hom MvPolynomial.C
      (Fin.cases (1 : P (R K)) (fun i : Fin 2 => MvPolynomial.X i))) _
  exact liftCongr (dvrDehom_eval K) _ _

theorem originalCobleDVRPlaneParameterization_eq_native :
    originalCobleDVRPlaneParameterization K=xZeroParameterization (R K) := by
  change Spec.map (CommRingCat.ofHom (originalCobleDVRPlaneDehom K))≫
      Proj.awayι (G (R K)) (MvPolynomial.X 0) (xZero_degree (R K)) Nat.zero_lt_one =
    Spec.map (CommRingCat.ofHom (xZeroDehom (R K)))≫
      Proj.awayι (G (R K)) (MvPolynomial.X 0) (xZero_degree (R K)) Nat.zero_lt_one
  exact congrArg (fun d : Away (G (R K)) (MvPolynomial.X (0 : Fin 3)) →+* P (R K) =>
    Spec.map (CommRingCat.ofHom d)≫Proj.awayι (G (R K)) (MvPolynomial.X 0)
      (xZero_degree (R K)) Nat.zero_lt_one) (dvr_native_dehom_eq K).symm

private theorem dehom_native_coefficient_map :
    (TauCeti.dehomogenize (R := L K) (0 : Fin 3)).toRingHom.comp (F K).toRingHom =
      (originalCobleDVRGenericAffineCoefficient K).comp
        (TauCeti.dehomogenize (R := R K) (0 : Fin 3)).toRingHom := by
  apply RingHom.ext
  intro x
  exact (TauCeti.map_dehomogenize (f K) (0 : Fin 3) x).symm

private theorem generic_native_Xzero_over_DVR :
    xZeroParameterization (L K)≫originalCobleDVRGenericPlaneToDVR K =
      Spec.map (CommRingCat.ofHom (originalCobleDVRGenericAffineCoefficient K))≫
        xZeroParameterization (R K) := by
  let d := (TauCeti.dehomogenize (R := L K) (0 : Fin 3)).toRingHom
  let dR := (TauCeti.dehomogenize (R := R K) (0 : Fin 3)).toRingHom
  let m := originalCobleDVRGenericAffineCoefficient K
  let hIr := originalCobleDVRGenericPlaneGradedMap_relevant K
  let xR := xZero (R K)
  let xL := xZero (L K)
  have hX : F K xR=xL := MvPolynomial.map_X _ _
  let hL : IsUnit (d xL) := (dehom_xZero (L K)).symm ▸ isUnit_one
  let hR : IsUnit (dR xR) := (dehom_xZero (R K)).symm ▸ isUnit_one
  have hF : IsUnit ((d.comp (F K).toRingHom) xR) := by
    change IsUnit (d (F K xR))
    exact (congrArg d hX).symm ▸ hL
  let a := Proj.awayι (G (R K)) xR (xZero_degree (R K)) Nat.zero_lt_one
  have hCut : Away.lift (G (R K)) (d.comp (F K).toRingHom) hF =
      m.comp (xZeroDehom (R K)) := by
    exact (liftCongr (dehom_native_coefficient_map K) hF (hR.map m)).trans
      (RingHom.comp_homogeneousLocalizationAwayLift (𝒜 := G (R K)) m dR hR).symm
  calc
    _ = Spec.map (CommRingCat.ofHom (Away.lift (G (L K)) d hL))≫
        Proj.awayι (G (L K)) xL (xZero_degree (L K)) Nat.zero_lt_one≫
        Proj.map (F K) hIr := Category.assoc _ _ _
    _ = Spec.map (CommRingCat.ofHom (Away.lift (G (R K)) (d.comp (F K).toRingHom) hF))≫a :=
      Proj.SpecMap_awayLift_awayι_comp_map (F K) hIr (xZero_degree (R K))
        Nat.zero_lt_one (xZero_degree (L K)) hX d hL hF
    _ = Spec.map (CommRingCat.ofHom (m.comp (xZeroDehom (R K))))≫a :=
      congrArg (fun e : Away (G (R K)) xR →+* P (L K) => Spec.map (CommRingCat.ofHom e)≫a) hCut
    _ = _ := by
      change Spec.map (CommRingCat.ofHom (m.comp (xZeroDehom (R K))))≫a =
        Spec.map (CommRingCat.ofHom m)≫Spec.map (CommRingCat.ofHom (xZeroDehom (R K)))≫a
      rw [CommRingCat.ofHom_comp,Spec.map_comp,Category.assoc]

theorem originalCobleDVRGenericPlaneParameterization_eq_native :
    originalCobleDVRGenericPlaneParameterization K=xZeroParameterization (L K) := by
  let p := originalCobleDVRGenericPlaneToDVR K
  let _ : IsOpenImmersion p := originalCobleDVRGenericPlaneToDVR_isOpenImmersion K
  apply (cancel_mono p).mp
  have h := originalCobleDVRGenericPlaneParameterization_over_DVR K
  exact h.trans ((congrArg (fun a => Spec.map (CommRingCat.ofHom
    (originalCobleDVRGenericAffineCoefficient K))≫a) (originalCobleDVRPlaneParameterization_eq_native K)).trans
      (generic_native_Xzero_over_DVR K).symm)

variable [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
theorem originalCobleDVRGenericProjectiveMark_native_eval (i : Fin 10) :
    originalCobleDVRGenericProjectiveMark K v i =
      Spec.map (CommRingCat.ofHom (MvPolynomial.eval
        (markCoordinate (mapArcMarks (f K) (originalCobleDVRMarkedArc K v) i))))≫
      xZeroParameterization (L K) :=
  congrArg (fun a => originalCobleDVRGenericMarkGraph K v i≫a)
    (originalCobleDVRGenericPlaneParameterization_eq_native K)

end EPIPaperISexticProj.E0AlgebraicSpecialization
