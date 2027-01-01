import EPIPaperISexticOriginalCobleDVRPlaneSexticActualOverlap
import EPIPaperISexticOriginalCobleDVRPlaneCartesian

/-! The fixed relative sextic really cuts to the original plane sextic
on all three physical coordinate charts. This includes the two charts
through the unmarked binary-axis points, not just the conductor chart. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory HomogeneousLocalization
open EPIPaperI.ActualPlaneChartZero (Poly₃)
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]
private abbrev G := originalCobleDVRPlaneGrading K
private abbrev H := EPIPaperI.ActualPlaneChartZero.grade K
private abbrev f := originalCobleDVRPlaneGradedCut K
private abbrev X (i : Fin 3) : MvPolynomial (Fin 3) (PowerSeries K) := MvPolynomial.X i
private abbrev X₀ (i : Fin 3) : Poly₃ K := MvPolynomial.X i
private abbrev D (i : Fin 3) := Proj.basicOpen (G K) (X K i)
private abbrev D₀ (i : Fin 3) := Proj.basicOpen (H K) ((f K) (X K i))

private theorem xGrade (i : Fin 3) : X K i ∈ G K 1 := MvPolynomial.isHomogeneous_X _ _

theorem originalCobleDVRPlaneGradedCut_fixed_sextic :
    (f K) (originalCobleDVRPlaneFixedHomogeneousSextic K) = literalSexticImplicitEquation K := by
  let p := MvPolynomial.map (σ := Fin 3) (PowerSeries.C : K →+* PowerSeries K)
  let q := MvPolynomial.map (σ := Fin 3) (PowerSeries.constantCoeff (R := K))
  have h : q.comp p = RingHom.id (Poly₃ K) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change q (p (MvPolynomial.C a)) = MvPolynomial.C a
      simp only [p,q,MvPolynomial.map_C,PowerSeries.constantCoeff_C]
    · intro a
      change q (p (MvPolynomial.X a)) = MvPolynomial.X a
      simp only [p,q,MvPolynomial.map_X]
  exact RingHom.congr_fun h (literalSexticImplicitEquation K)

theorem originalCobleDVRPlaneGradedCut_coordinate (i : Fin 3) :
    (f K) (X K i) = X₀ K i :=
  MvPolynomial.map_X (PowerSeries.constantCoeff (R := K)) i

private theorem oldSexticGrade : literalSexticImplicitEquation K ∈ H K (6 • (1 : ℕ)) := by
  have h : literalSexticImplicitEquation K ∈ EPIPaperI.ActualPlaneChartZero.grade K 6 :=
    (MvPolynomial.mem_homogeneousSubmodule (6 : ℕ) (literalSexticImplicitEquation K)).mpr
      (literalSexticImplicitEquation_homogeneous K)
  exact (congrArg (fun n : ℕ => literalSexticImplicitEquation K ∈ EPIPaperI.ActualPlaneChartZero.grade K n)
    (Nat.mul_one 6)).mpr h

abbrev originalCobleDVRPlaneOldSexticAfterExactCut (i : Fin 3) :
    Away (H K) ((f K) (X K i)) :=
  Away.mk (H K) ((f K).map_mem (xGrade K i)) 6 (literalSexticImplicitEquation K) (oldSexticGrade K)

theorem originalCobleDVRPlaneGradedCut_sextic_fraction (i : Fin 3) :
    Away.map (f K) (X K i) (originalCobleDVRPlaneFixedSexticFraction K i) =
      originalCobleDVRPlaneOldSexticAfterExactCut K i := by
  change Away.map (f K) (X K i) (Away.mk (G K) (xGrade K i) 6
    (originalCobleDVRPlaneFixedHomogeneousSextic K)
    (originalCobleDVRPlaneFixedHomogeneousSextic_degree K)) = _
  rw [Away.map_mk]
  apply val_injective (Submonoid.powers ((f K) (X K i)))
  rw [Away.val_mk,Away.val_mk]
  exact congrArg (fun x => Localization.mk x _) (originalCobleDVRPlaneGradedCut_fixed_sextic K)

theorem originalCobleDVRPlaneGradedCut_sextic_actual_sections (i : Fin 3) :
    let h : D₀ K i ≤ (originalCobleDVRPlaneCut K) ⁻¹ᵁ D K i := le_rfl
    (originalCobleDVRPlaneCut K).appLE (D K i) (D₀ K i) h
      (Proj.awayToSection (G K) (X K i) (originalCobleDVRPlaneFixedSexticFraction K i)) =
      Proj.awayToSection (H K) ((f K) (X K i)) (originalCobleDVRPlaneOldSexticAfterExactCut K i) := by
  let map := f K
  let hIr : HomogeneousIdeal.irrelevant (H K) ≤ (HomogeneousIdeal.irrelevant (G K)).map map :=
    HomogeneousIdeal.irrelevant_le_map_of_surjective map
      (MvPolynomial.map_surjective (σ := Fin 3) (PowerSeries.constantCoeff (R := K))
        PowerSeries.constantCoeff_surj)
  let s := originalCobleDVRPlaneFixedSexticFraction K i
  have e := Proj.awayToSection_comp_appLE map hIr (xGrade K i)
  exact (ConcreteCategory.congr_hom e s).trans
    (congrArg (Proj.awayToSection (H K) (map (X K i)))
      (originalCobleDVRPlaneGradedCut_sextic_fraction K i))

end EPIPaperISexticProj.E0AlgebraicSpecialization
