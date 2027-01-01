import EPIPaperISexticOriginalAxisActualChart

/-! The true affine rings of the two coordinate charts of the actual
closed immersion. Identify the dehomogenized relation and actual endpoint
residues, without substituting another curve or using source-branch jets. -/
noncomputable section
open HomogeneousLocalization AlgebraicGeometry CategoryTheory
namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] (b : Bool)

def literalOriginalAxisEquationIdeal : Ideal (AffPlane K) :=
  Ideal.span ({literalOriginalAxisEquation K b} : Set (AffPlane K))

abbrev LiteralOriginalAxisHypersurface := AffPlane K ⧸ literalOriginalAxisEquationIdeal K b

private def axisReadOnPlanePoly : SexticPlanePoly K →+* LiteralOriginalAxisHypersurface K b :=
  (Ideal.Quotient.mk (literalOriginalAxisEquationIdeal K b)).comp
    (literalOriginalAxisDehom K b).toRingHom

private theorem axisReadOnPlanePoly_F :
    axisReadOnPlanePoly K b (literalSexticImplicitEquation K) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

private def axisReadOnHomogeneousQuot [CharZero K] :
    SexticLiteralQuot K →+* LiteralOriginalAxisHypersurface K b :=
  Ideal.Quotient.lift (literalSexticProjectiveIdeal K) (axisReadOnPlanePoly K b) (fun p hp => by
    rw [literalSexticOriginalProjectiveIdeal_eq_span_implicitEquation K] at hp
    obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hp
    rw [map_mul, axisReadOnPlanePoly_F, zero_mul])

private theorem axisRead_den_unit [CharZero K] :
    IsUnit (axisReadOnHomogeneousQuot K b
      (literalSexticGradedQuotientHom K (planeY K (literalOriginalAxisDen b)))) := by
  change IsUnit (Ideal.Quotient.mk (literalOriginalAxisEquationIdeal K b)
    (literalOriginalAxisDehom K b (planeY K (literalOriginalAxisDen b))))
  rw [literalOriginalAxisDehom_den, map_one]
  exact isUnit_one

def literalOriginalAxisNamedRead [CharZero K] :
    LiteralOriginalAxisNamedChart K b →+* LiteralOriginalAxisHypersurface K b :=
  Away.lift (literalSexticQuotientPiece K) (axisReadOnHomogeneousQuot K b)
    (axisRead_den_unit K b)

theorem literalOriginalAxisNamedRead_comp_chart [CharZero K] :
    (literalOriginalAxisNamedRead K b).comp
      (literalSexticGradedChartQuotient K (literalOriginalAxisDen b)) =
    (Ideal.Quotient.mk (literalOriginalAxisEquationIdeal K b)).comp
      (literalOriginalAxisPlaneRead K b).toRingHom := by
  let i := literalOriginalAxisDen b
  let ψ := (axisReadOnHomogeneousQuot K b).comp (literalSexticGradedQuotientHom K).toRingHom
  let hψ : IsUnit (ψ (planeY K i)) := axisRead_den_unit K b
  have hUnit : hψ.unit = 1 := by
    apply Units.ext
    have hz : ψ (planeY K i) = 1 := by
      change Ideal.Quotient.mk (literalOriginalAxisEquationIdeal K b)
        (literalOriginalAxisDehom K b (planeY K i)) = 1
      rw [literalOriginalAxisDehom_den, map_one]
    exact (IsUnit.unit_spec hψ).trans hz
  have hMap : (literalOriginalAxisNamedRead K b).comp (literalSexticGradedChartQuotient K i) =
      Away.lift (planeGrade K) ψ hψ :=
    Away.lift_comp_map (axisReadOnHomogeneousQuot K b)
      (literalSexticGradedQuotientHom K) (axisRead_den_unit K b)
  apply RingHom.ext
  intro z
  obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective (planeGrade K) (planeY_grade K i) z
  change ((literalOriginalAxisNamedRead K b).comp (literalSexticGradedChartQuotient K i))
      (Away.mk (planeGrade K) (planeY_grade K i) n p hp) =
    Ideal.Quotient.mk (literalOriginalAxisEquationIdeal K b)
      (literalOriginalAxisPlaneRead K b (Away.mk (planeGrade K) (planeY_grade K i) n p hp))
  rw [hMap, Away.lift_mk, hUnit, one_pow, inv_one]
  let S := LiteralOriginalAxisHypersurface K b
  change ψ p * ((1 : Sˣ) : S) = _
  have hcoe : ((1 : Sˣ) : S) = (1 : S) := rfl
  have hψp : ψ p = Ideal.Quotient.mk (literalOriginalAxisEquationIdeal K b)
      (literalOriginalAxisDehom K b p) := rfl
  have hread := literalOriginalAxisPlaneRead_mk K b n p hp
  exact ((congrArg (fun u : S => ψ p * u) hcoe).trans (mul_one (ψ p))).trans
    (hψp.trans ((congrArg (Ideal.Quotient.mk (literalOriginalAxisEquationIdeal K b)) hread).symm))

theorem literalOriginalAxisNamedRead_comp_polynomial [CharZero K] :
    (literalOriginalAxisNamedRead K b).comp (literalOriginalAxisPolynomialToChart K b) =
      Ideal.Quotient.mk (literalOriginalAxisEquationIdeal K b) := by
  apply RingHom.ext
  intro p
  have h := RingHom.congr_fun (literalOriginalAxisNamedRead_comp_chart K b)
    (literalOriginalAxisPlaneWrite K b p)
  change literalOriginalAxisNamedRead K b (literalOriginalAxisPolynomialToChart K b p) =
    Ideal.Quotient.mk (literalOriginalAxisEquationIdeal K b)
      (literalOriginalAxisPlaneRead K b (literalOriginalAxisPlaneWrite K b p)) at h
  have hRW : literalOriginalAxisPlaneRead K b (literalOriginalAxisPlaneWrite K b p) = p :=
    literalOriginalAxisPlaneRead_write_apply K b p
  rw [hRW] at h
  exact h

theorem literalOriginalAxisPolynomialToChart_F :
    literalOriginalAxisPolynomialToChart K b (literalOriginalAxisEquation K b) = 0 := by
  let i := literalOriginalAxisDen b
  let f := literalSexticImplicitEquation K
  have hf : f ∈ planeGrade K (6 • (1 : ℕ)) := literalSexticImplicitEquation_homogeneous K
  let z := Away.mk (planeGrade K) (planeY_grade K i) 6 f hf
  have hRead : literalOriginalAxisPlaneRead K b z = literalOriginalAxisEquation K b :=
    literalOriginalAxisPlaneRead_mk K b 6 f hf
  have hw : literalOriginalAxisPlaneWrite K b (literalOriginalAxisEquation K b) = z :=
    (congrArg (literalOriginalAxisPlaneWrite K b) hRead.symm).trans
      (literalOriginalAxisPlaneWrite_read K b z)
  have hF : literalSexticGradedQuotientHom K f = 0 := by
    change Ideal.Quotient.mk (literalSexticProjectiveIdeal K) f = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (literalSexticImplicitEquation_mem K)
  change literalSexticGradedChartQuotient K i
    (literalOriginalAxisPlaneWrite K b (literalOriginalAxisEquation K b)) = 0
  rw [hw]
  change Away.map (literalSexticGradedQuotientHom K) (planeY K i)
    (Away.mk (planeGrade K) (planeY_grade K i) 6 f hf) = 0
  apply HomogeneousLocalization.val_injective _
  rw [Away.map_mk, Away.val_mk, HomogeneousLocalization.val_zero,
    Localization.mk_eq_mk'_apply, hF, IsLocalization.mk'_zero]

theorem literalOriginalAxisPolynomialToChart_ker [CharZero K] :
    (literalOriginalAxisPolynomialToChart K b).ker = literalOriginalAxisEquationIdeal K b := by
  apply le_antisymm
  · intro p hp
    have hz := RingHom.mem_ker.mp hp
    have h := RingHom.congr_fun (literalOriginalAxisNamedRead_comp_polynomial K b) p
    change literalOriginalAxisNamedRead K b (literalOriginalAxisPolynomialToChart K b p) =
      Ideal.Quotient.mk (literalOriginalAxisEquationIdeal K b) p at h
    rw [hz, map_zero] at h
    exact Ideal.Quotient.eq_zero_iff_mem.mp h.symm
  · apply Ideal.span_le.mpr
    intro p hp
    have he : p = literalOriginalAxisEquation K b := Set.mem_singleton_iff.mp hp
    exact RingHom.mem_ker.mpr ((congrArg (literalOriginalAxisPolynomialToChart K b) he).trans
      (literalOriginalAxisPolynomialToChart_F K b))

def literalOriginalAxisHypersurfaceToNamed [CharZero K] :
    LiteralOriginalAxisHypersurface K b ≃+* LiteralOriginalAxisNamedChart K b :=
  (Ideal.quotEquivOfEq (literalOriginalAxisPolynomialToChart_ker K b).symm).trans
    ((literalOriginalAxisPolynomialToChart K b).quotientKerEquivOfSurjective
      (literalOriginalAxisPolynomialToChart_surjective K b))

theorem literalOriginalAxisHypersurfaceToNamed_mk [CharZero K] (p : AffPlane K) :
    literalOriginalAxisHypersurfaceToNamed K b (Ideal.Quotient.mk (literalOriginalAxisEquationIdeal K b) p) =
      literalOriginalAxisPolynomialToChart K b p := by
  change ((literalOriginalAxisPolynomialToChart K b).quotientKerEquivOfSurjective
    (literalOriginalAxisPolynomialToChart_surjective K b))
      ((Ideal.quotEquivOfEq (literalOriginalAxisPolynomialToChart_ker K b).symm)
        (Ideal.Quotient.mk (literalOriginalAxisEquationIdeal K b) p)) = _
  rw [Ideal.quotEquivOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk]

def literalOriginalAxisHypersurfaceOrigin : LiteralOriginalAxisHypersurface K b →+* K :=
  Ideal.Quotient.lift (literalOriginalAxisEquationIdeal K b) (literalOriginalAxisOrigin K) (fun p hp => by
    obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hp
    rw [map_mul, literalOriginalAxisOrigin_onEquation, zero_mul])

def literalOriginalAxisNamedOrigin [CharZero K] : LiteralOriginalAxisNamedChart K b →+* K :=
  (literalOriginalAxisHypersurfaceOrigin K b).comp (literalOriginalAxisNamedRead K b)

theorem literalOriginalAxisNamedOrigin_polynomial [CharZero K] (p : AffPlane K) :
    literalOriginalAxisNamedOrigin K b (literalOriginalAxisPolynomialToChart K b p) =
      literalOriginalAxisOrigin K p := by
  have h := RingHom.congr_fun (literalOriginalAxisNamedRead_comp_polynomial K b) p
  change literalOriginalAxisNamedRead K b (literalOriginalAxisPolynomialToChart K b p) =
    Ideal.Quotient.mk (literalOriginalAxisEquationIdeal K b) p at h
  rw [literalOriginalAxisNamedOrigin, RingHom.comp_apply, h]
  rfl

end EPIPaperISexticProj
