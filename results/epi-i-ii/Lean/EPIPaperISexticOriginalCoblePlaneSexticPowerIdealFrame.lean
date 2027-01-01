import EPIPaperISexticOriginalCoblePlaneSexticPowerFrame
import EPIPaperISexticOriginalCoblePlaneSexticIdealAmbientImage
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-! The coefficient already used for the genuine F^q multiplier also
generates the genuine original Q ideal power, on the same plane chart. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace HomogeneousLocalization
open AlgebraicGeometry.Scheme.IdealSheafData
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K]

abbrev originalCobleSexticPowerAffineOpen (i : Fin 3) : (Proj (planeGrade K)).affineOpens :=
  ⟨Proj.basicOpen (planeGrade K) (planeY K i),
    Proj.isAffineOpen_basicOpen (planeGrade K) (planeY K i) (planeY_grade K i) Nat.zero_lt_one⟩

theorem originalCoblePlaneSexticCoefficient_eq_away (i : Fin 3) :
    originalCoblePlaneSexticCoefficient K i =
      Proj.awayToSection (planeGrade K) (planeY K i) (originalCoblePlaneChartSextic K i) := by
  apply Proj.ext
  funext x
  apply HomogeneousLocalization.val_injective
  let y : Proj.basicOpen (planeGrade K) (planeY K i) := x
  have h₁ := originalCoblePlaneSexticCoefficient_value K i y
  have h₂ := Proj.val_awayToSection_mk_apply (planeY_grade K i) 6
    (literalSexticImplicitEquation K) (literalSexticImplicitEquation_homogeneous K) y
  exact h₁.trans ((congrArg (Localization.mk (literalSexticImplicitEquation K))
    (Subtype.ext rfl)).trans h₂.symm)

private theorem span_of_sections_on_equal_open {X : Scheme.{u}}
    (D : X.IdealSheafData) {U V : X.Opens} (hVU : V ≤ U) (h : V = U) (a : Γ(X,U))
    (ha : D.sections V = Ideal.span
      (Set.singleton (X.presheaf.map (homOfLE hVU).op a))) :
    D.sections U = Ideal.span (Set.singleton a) := by
  subst V
  have hId : homOfLE hVU = 𝟙 U := Subsingleton.elim _ _
  have hr : X.presheaf.map (homOfLE hVU).op = 𝟙 (X.presheaf.obj (op U)) :=
    (congrArg (fun m : U ⟶ U => X.presheaf.map m.op) hId).trans (X.presheaf.map_id (op U))
  exact ha.trans (congrArg (fun x : Γ(X,U) => Ideal.span (Set.singleton x))
    (ConcreteCategory.congr_hom hr a))

variable [CharZero K]

theorem originalCoblePlaneSexticIdeal_on_actual_standard_open (i : Fin 3) :
    (literalSexticOriginalQuotientToPlane K).ker.ideal (originalCobleSexticPowerAffineOpen K i) =
      Ideal.span (Set.singleton (originalCoblePlaneSexticCoefficient K i)) := by
  let X := Proj (planeGrade K)
  let U := (originalCobleSexticPowerAffineOpen K i).val
  let D := (literalSexticOriginalQuotientToPlane K).ker
  let _ : IsAffine U.toScheme := (originalCobleSexticPowerAffineOpen K i).property
  let V : U.toScheme.affineOpens := ⟨⊤, isAffineOpen_top U.toScheme⟩
  let B := U.ι.opensFunctor.obj V.val
  have hB : B = U := U.ι_image_top
  let c : Γ(X,U) := Proj.awayToSection (planeGrade K) (planeY K i)
    (originalCoblePlaneChartSextic K i)
  have hOld : D.sections B = Ideal.span (Set.singleton
      (X.presheaf.map (homOfLE hB.le).op c)) :=
    originalCoblePlaneSexticIdeal_sections_on_chart_image K i V
  exact (D.sections_eq_ideal (originalCobleSexticPowerAffineOpen K i)).symm.trans
    ((span_of_sections_on_equal_open D hB.le hB c hOld).trans
      (congrArg (fun z : Γ(X,U) => Ideal.span (Set.singleton z))
        (originalCoblePlaneSexticCoefficient_eq_away K i).symm))

theorem originalCoblePlaneSexticIdealPower_on_actual_standard_open (q : ℕ) (i : Fin 3) :
    ((literalSexticOriginalQuotientToPlane K).ker ^ q).ideal (originalCobleSexticPowerAffineOpen K i) =
      Ideal.span (Set.singleton (originalCoblePlaneSexticPowerChartCoefficient K q i)) := by
  change ((literalSexticOriginalQuotientToPlane K).ker.ideal
    (originalCobleSexticPowerAffineOpen K i)) ^ q =
      Ideal.span (Set.singleton (originalCoblePlaneSexticCoefficient K i ^ q))
  exact (congrArg (fun J => J ^ q) (originalCoblePlaneSexticIdeal_on_actual_standard_open K i)).trans
    (Ideal.span_singleton_pow (originalCoblePlaneSexticCoefficient K i) q)

end EPIPaperISexticProj
