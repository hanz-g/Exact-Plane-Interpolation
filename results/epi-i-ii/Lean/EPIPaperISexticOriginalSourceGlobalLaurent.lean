import EPIPaperISexticOriginalSourceGlobalXZ
import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic

/-! Read the original common X/Z localization into Laurent polynomials,
with the actual two standard coordinate maps and the resulting constant
readback of every original global section on the original X chart. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite HomogeneousLocalization
open scoped AlgebraicGeometry Polynomial

namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]

private abbrev origVar (i : Fin 2) : Poly K := MvPolynomial.X i

private theorem origVar_deg (i : Fin 2) : origVar K i ∈ grade K 1 :=
  (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X K i)

private def origLaurentEval : Poly K →ₐ[K] LaurentPolynomial K :=
  MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then 1 else LaurentPolynomial.T 1)

private theorem origLaurentEval_X : origLaurentEval K (origVar K 0) = 1 :=
  (MvPolynomial.aeval_X (R := K) (fun i : Fin 2 =>
    if i = 0 then (1 : LaurentPolynomial K) else LaurentPolynomial.T 1) (0 : Fin 2)).trans
      (ite_eq_left rfl)

private theorem origLaurentEval_Z : origLaurentEval K (origVar K 1) = LaurentPolynomial.T 1 :=
  (MvPolynomial.aeval_X (R := K) (fun i : Fin 2 =>
    if i = 0 then (1 : LaurentPolynomial K) else LaurentPolynomial.T 1) (1 : Fin 2)).trans
      (ite_eq_right (by decide : (1 : Fin 2) ≠ 0))

private theorem origLaurentEval_axisX_unit : IsUnit (origLaurentEval K (origVar K 0)) :=
  (origLaurentEval_X K).symm ▸ isUnit_one

private theorem origLaurentEval_axisZ_unit : IsUnit (origLaurentEval K (origVar K 1)) :=
  (origLaurentEval_Z K).symm ▸ LaurentPolynomial.isUnit_T (R := K) 1

private theorem origLaurentEval_denom_unit :
    IsUnit (origLaurentEval K (origVar K 0 * origVar K 1)) := by
  rw [map_mul]
  exact (origLaurentEval_axisX_unit K).mul (origLaurentEval_axisZ_unit K)

private def origLaurentLift (g : Poly K) (hg : IsUnit (origLaurentEval K g)) :
    Away (grade K) g →ₐ[K] LaurentPolynomial K where
  __ := Away.lift (grade K) (origLaurentEval K).toRingHom hg
  commutes' a := by
    change Away.lift (grade K) (origLaurentEval K).toRingHom hg
      (algebraMap (grade K 0) (Away (grade K) g) (algebraMap K (grade K 0) a)) =
      algebraMap K (LaurentPolynomial K) a
    rw [Away.lift_algebraMap, SetLike.GradeZero.coe_algebraMap]
    exact (origLaurentEval K).commutes a

def originalSourceXZLaurent : OriginalSourceXZCoordinateRing K →ₐ[K] LaurentPolynomial K :=
  origLaurentLift K (origVar K 0 * origVar K 1) (origLaurentEval_denom_unit K)

private theorem origLaurent_compX :
    (originalSourceXZLaurent K).toRingHom.comp (originalSourceXZRingFromX K) =
      (origLaurentLift K (origVar K 0) (origLaurentEval_axisX_unit K)).toRingHom :=
  Away.lift_comp_awayMap (𝒜 := grade K) (origLaurentEval K).toRingHom (origVar_deg K 1) rfl
    (origLaurentEval_denom_unit K) (origLaurentEval_axisX_unit K)

private theorem origLaurent_compZ :
    (originalSourceXZLaurent K).toRingHom.comp (originalSourceXZRingFromZ K) =
      (origLaurentLift K (origVar K 1) (origLaurentEval_axisZ_unit K)).toRingHom :=
  Away.lift_comp_awayMap (𝒜 := grade K) (origLaurentEval K).toRingHom (origVar_deg K 0) (mul_comm _ _)
    (origLaurentEval_denom_unit K) (origLaurentEval_axisZ_unit K)

private def origLaurentTUnit : (LaurentPolynomial K)ˣ where
  val := LaurentPolynomial.T 1
  inv := LaurentPolynomial.T (-1)
  val_inv := by rw [← LaurentPolynomial.T_add, show (1 + -1 : ℤ) = 0 by decide, LaurentPolynomial.T_zero]
  inv_val := by rw [← LaurentPolynomial.T_add, show (-1 + 1 : ℤ) = 0 by decide, LaurentPolynomial.T_zero]

set_option backward.isDefEq.respectTransparency false in
private theorem origLaurentLift_X_read :
    origLaurentLift K (origVar K 0) (origLaurentEval_axisX_unit K)
      (EPIPaperISexticChartNorm.awayXRatio (R := K) (0 : Fin 2) 1) = LaurentPolynomial.T 1 := by
  have hu : (origLaurentEval_axisX_unit K).unit = 1 :=
    Units.ext ((origLaurentEval_axisX_unit K).unit_spec.trans (origLaurentEval_X K))
  change Away.lift (grade K) (origLaurentEval K).toRingHom (origLaurentEval_axisX_unit K)
    (EPIPaperISexticChartNorm.awayXRatio (R := K) (0 : Fin 2) 1) = _
  rw [EPIPaperISexticChartNorm.awayXRatio_def, Away.lift_mk, pow_one, hu]
  change origLaurentEval K (origVar K 1) * 1 = LaurentPolynomial.T 1
  exact (mul_one _).trans (origLaurentEval_Z K)

set_option backward.isDefEq.respectTransparency false in
private theorem origLaurentLift_Z_read :
    origLaurentLift K (origVar K 1) (origLaurentEval_axisZ_unit K)
      (EPIPaperISexticChartNorm.awayXRatio (R := K) (1 : Fin 2) 0) = LaurentPolynomial.T (-1) := by
  have hu : (origLaurentEval_axisZ_unit K).unit = origLaurentTUnit K :=
    Units.ext ((origLaurentEval_axisZ_unit K).unit_spec.trans (origLaurentEval_Z K))
  change Away.lift (grade K) (origLaurentEval K).toRingHom (origLaurentEval_axisZ_unit K)
    (EPIPaperISexticChartNorm.awayXRatio (R := K) (1 : Fin 2) 0) = _
  rw [EPIPaperISexticChartNorm.awayXRatio_def, Away.lift_mk, pow_one, hu]
  change origLaurentEval K (origVar K 0) * LaurentPolynomial.T (-1) = LaurentPolynomial.T (-1)
  exact (congrArg (fun a : LaurentPolynomial K => a * LaurentPolynomial.T (-1))
    (origLaurentEval_X K)).trans (one_mul _)

theorem originalSourceXZLaurent_read_X (p : K[X]) :
    originalSourceXZLaurent K (originalSourceXZRingFromX K (literalOriginalSourceXIso K p)) =
      p.toLaurent := by
  have hp : (origLaurentLift K (origVar K 0) (origLaurentEval_axisX_unit K)).comp
      (literalOriginalSourceXIso K).toAlgHom = Polynomial.toLaurentAlg := by
    apply Polynomial.algHom_ext
    change origLaurentLift K (origVar K 0) (origLaurentEval_axisX_unit K)
        (literalOriginalSourceXIso K (Polynomial.X : K[X])) = Polynomial.toLaurent Polynomial.X
    rw [literalOriginalSourceXIso_X, literalOriginalSourceXCoord, Polynomial.toLaurent_X]
    exact origLaurentLift_X_read K
  exact (DFunLike.congr_fun (origLaurent_compX K) (literalOriginalSourceXIso K p)).trans
    (DFunLike.congr_fun hp p)

theorem originalSourceXZLaurent_read_Z (q : K[X]) :
    originalSourceXZLaurent K (originalSourceXZRingFromZ K (zIso K q)) =
      LaurentPolynomial.invert q.toLaurent := by
  have hq : (origLaurentLift K (origVar K 1) (origLaurentEval_axisZ_unit K)).comp
      (zIso K).toAlgHom = (LaurentPolynomial.invert (R := K)).toAlgHom.comp
        Polynomial.toLaurentAlg := by
    apply Polynomial.algHom_ext
    change origLaurentLift K (origVar K 1) (origLaurentEval_axisZ_unit K)
        (Polynomial.aeval (zCoord K) (Polynomial.X : K[X])) =
      LaurentPolynomial.invert (Polynomial.toLaurent (Polynomial.X : K[X]))
    rw [Polynomial.aeval_X, zCoord, Polynomial.toLaurent_X, LaurentPolynomial.invert_T]
    exact origLaurentLift_Z_read K
  exact (DFunLike.congr_fun (origLaurent_compZ K) (zIso K q)).trans (DFunLike.congr_fun hq q)

set_option backward.isDefEq.respectTransparency false in
theorem originalSourceGlobalChartX_constant (s : Γ(Proj (grade K), ⊤)) :
    ∃ a : K, originalSourceGlobalChartRingRead K 0 s = algebraMap K (Std K (Fin 2) 0) a := by
  let p := (literalOriginalSourceXIso K).symm (originalSourceGlobalChartRingRead K 0 s)
  let q := (zIso K).symm (originalSourceGlobalChartRingRead K 1 s)
  have hp : literalOriginalSourceXIso K p = originalSourceGlobalChartRingRead K 0 s :=
    (literalOriginalSourceXIso K).apply_symm_apply _
  have hq : zIso K q = originalSourceGlobalChartRingRead K 1 s := (zIso K).apply_symm_apply _
  have h : originalSourceXZRingFromX K (originalSourceGlobalChartRingRead K 0 s) =
      originalSourceXZRingFromZ K (originalSourceGlobalChartRingRead K 1 s) :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (originalSourceGlobalChartRingRead_XZ K)) s
  have he := (congrArg (originalSourceXZRingFromX K) hp).trans
    (h.trans (congrArg (originalSourceXZRingFromZ K) hq.symm))
  have hl : p.toLaurent = LaurentPolynomial.invert q.toLaurent :=
    (originalSourceXZLaurent_read_X K p).symm.trans
      ((congrArg (originalSourceXZLaurent K) he).trans (originalSourceXZLaurent_read_Z K q))
  refine ⟨q.coeff 0, hp.symm.trans
    ((congrArg (literalOriginalSourceXIso K)
      (originalSourceLaurent_matching_constant K p q hl)).trans ?_)⟩
  rw [← Polynomial.algebraMap_eq]
  exact (literalOriginalSourceXIso K).commutes _

end EPIPaperISexticProj
