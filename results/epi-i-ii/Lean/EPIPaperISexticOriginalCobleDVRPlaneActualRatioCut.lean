import EPIPaperISexticOriginalCobleDVRPlaneSexticActualOldCut
import EPIPaperISexticOriginalCobleGammaPlaneActualSectionRatios

/-! The degree-one plane coefficient specializes on precisely the same
relative plane and old denominator. This is the ratio needed to compare
the original finite corrected conormal with the physical punctured axis;
the degree-six sextic itself is already separately verified. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory HomogeneousLocalization Opposite
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]
private abbrev G := originalCobleDVRPlaneGrading K
private abbrev H := planeGrade K
private abbrev f := originalCobleDVRPlaneGradedCut K
private abbrev X (i : Fin 3) : MvPolynomial (Fin 3) (PowerSeries K) := MvPolynomial.X i
private abbrev x (i : Fin 3) := (f K) (X K i)
private abbrev D (i : Fin 3) := Proj.basicOpen (G K) (X K i)
private abbrev d (i : Fin 3) := Proj.basicOpen (H K) (x K i)
private abbrev D₀ (i : Fin 3) := Proj.basicOpen (H K) (planeY K i)
private abbrev S := Proj (H K)
private theorem hX (i : Fin 3) : X K i∈G K 1 := MvPolynomial.isHomogeneous_X _ _
private abbrev h (i : Fin 3) := (f K).map_mem (hX K i)

def originalCobleDVRPlaneOldRatioAfterExactCut (i j : Fin 3) : Away (H K) (x K i) :=
  Away.mk (H K) (h K i) 1 (x K j) (h K j)

theorem originalCobleDVRPlaneGradedCut_ratio_actual_sections (i j : Fin 3) :
    (originalCobleDVRPlaneCut K).appLE (D K i) (d K i) le_rfl
      (Proj.awayToSection (G K) (X K i) (originalCobleDVRPlaneActualCoordinateRatio K i j)) =
      Proj.awayToSection (H K) (x K i) (originalCobleDVRPlaneOldRatioAfterExactCut K i j) := by
  let hIr : HomogeneousIdeal.irrelevant (H K) ≤ (HomogeneousIdeal.irrelevant (G K)).map (f K) :=
    HomogeneousIdeal.irrelevant_le_map_of_surjective (f K)
      (MvPolynomial.map_surjective (σ := Fin 3) (PowerSeries.constantCoeff (R := K))
        PowerSeries.constantCoeff_surj)
  let a := originalCobleDVRPlaneActualCoordinateRatio K i j
  have ha : Away.map (f K) (X K i) a = originalCobleDVRPlaneOldRatioAfterExactCut K i j := by
    change Away.map (f K) (X K i) (Away.mk (G K) (hX K i) 1 (X K j) (hX K j)) = _
    exact Away.map_mk (f K) (X K i) (hX K i) 1 (X K j) (hX K j)
  have e := Proj.awayToSection_comp_appLE (f K) hIr (hX K i)
  exact (ConcreteCategory.congr_hom e a).trans (congrArg (Proj.awayToSection (H K) (x K i)) ha)

private theorem transport_old_fraction (b b' a a' : MvPolynomial (Fin 3) K)
    (hb : b∈H K 1) (hb' : b'∈H K 1) (ha : a∈H K 1) (ha' : a'∈H K 1)
    (eb : b=b') (ea : a=a') :
    ((S K).presheaf.map (eqToHom (congrArg (Proj.basicOpen (H K)) eb).symm).op)
      (Proj.awayToSection (H K) b (Away.mk (H K) hb 1 a ha)) =
    Proj.awayToSection (H K) b' (Away.mk (H K) hb' 1 a' ha') := by
  subst b'
  subst a'
  simp only [eqToHom_refl,op_id]
  exact ConcreteCategory.congr_hom ((S K).presheaf.map_id (op (Proj.basicOpen (H K) b)))
    (Proj.awayToSection (H K) b (Away.mk (H K) hb 1 a ha))

theorem originalCobleDVRPlaneOldRatioAfterExactCut_identifies_original_ratio
    (i j : Fin 3) {T : Scheme.{u}} (g : T ⟶ S K) (U : T.Opens)
    (hx : U≤g⁻¹ᵁ d K i) (hy : U≤g⁻¹ᵁ D₀ K i) :
    g.appLE (d K i) U hx (Proj.awayToSection (H K) (x K i) (originalCobleDVRPlaneOldRatioAfterExactCut K i j)) =
    g.appLE (D₀ K i) U hy (Proj.awayToSection (H K) (planeY K i) (literalTargetRatio K i j)) := by
  have ei : x K i=planeY K i := originalCobleDVRPlaneGradedCut_coordinate K i
  have ej : x K j=planeY K j := originalCobleDVRPlaneGradedCut_coordinate K j
  let e := congrArg (Proj.basicOpen (H K)) ei
  let ι := (eqToHom e.symm).op
  have hle : D₀ K i≤d K i := e.symm.le
  have hι : ι=(homOfLE hle).op := Subsingleton.elim _ _
  have hm : (S K).presheaf.map ι ≫ g.appLE (D₀ K i) U hy = g.appLE (d K i) U hx :=
    (congrArg (fun z => (S K).presheaf.map z ≫ g.appLE (D₀ K i) U hy) hι).trans
      (g.map_appLE hy (homOfLE hle).op)
  let a := Proj.awayToSection (H K) (x K i) (originalCobleDVRPlaneOldRatioAfterExactCut K i j)
  have ha := transport_old_fraction K (x K i) (planeY K i) (x K j) (planeY K j)
    (h K i) (planeY_grade K i) (h K j) (planeY_grade K j) ei ej
  exact (ConcreteCategory.congr_hom hm a).symm.trans
    (congrArg (g.appLE (D₀ K i) U hy) ha)

end EPIPaperISexticProj.E0AlgebraicSpecialization
