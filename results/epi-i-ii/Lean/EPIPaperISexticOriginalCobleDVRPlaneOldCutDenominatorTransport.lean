import EPIPaperISexticOriginalCobleDVRPlaneSexticActualOldCut
import EPIPaperISexticOriginalCobleOldPuncturedPlaneSexticFrameOverlap

/-! The exact physical old-cut denominator and the original Y_i denominator give the same
section, on the same actual old affine. No change of original plane or ambient sextic. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory HomogeneousLocalization Opposite
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]

private abbrev H := planeGrade K
private abbrev A := MvPolynomial (Fin 3) K
private abbrev Standard := Proj (H K)
private abbrev X (i : Fin 3) : MvPolynomial (Fin 3) (PowerSeries K) := MvPolynomial.X i
private abbrev x (i : Fin 3) := (originalCobleDVRPlaneGradedCut K) (X K i)
private abbrev B (b : A K) : (Standard K).Opens := Proj.basicOpen (H K) b

private theorem old_six_hom :
    literalSexticImplicitEquation K ∈ H K (6 • (1 : ℕ)) := by
  have h : literalSexticImplicitEquation K ∈ H K 6 :=
    (MvPolynomial.mem_homogeneousSubmodule 6 _).mpr (literalSexticImplicitEquation_homogeneous K)
  simpa only [Nat.nsmul_eq_mul,Nat.mul_one] using h

private abbrev fs (b : A K) (hb : b∈H K 1) :=
  Proj.awayToSection (H K) b (Away.mk (H K) hb 6 (literalSexticImplicitEquation K) (old_six_hom K))

private theorem same_old_six_fraction (b d : A K) (hb : b∈H K 1) (hd : d∈H K 1) (e : b=d) :
    ((Standard K).presheaf.map (eqToHom (congrArg (B K) e).symm).op) (fs K b hb) =
      fs K d hd := by
  subst d
  simp only [eqToHom_refl,op_id]
  exact ConcreteCategory.congr_hom ((Standard K).presheaf.map_id (op (B K b))) (fs K b hb)

theorem originalCobleDVRPlaneOldSexticAfterExactCut_pullback_identifies_original_F
    (i : Fin 3) {T : Scheme.{u}} (g : T ⟶ Standard K) (U : T.Opens)
    (hx : U ≤ g ⁻¹ᵁ B K (x K i)) (hy : U ≤ g ⁻¹ᵁ B K (planeY K i)) :
    g.appLE (B K (x K i)) U hx
      (Proj.awayToSection (H K) (x K i) (originalCobleDVRPlaneOldSexticAfterExactCut K i)) =
    g.appLE (B K (planeY K i)) U hy
      (Proj.awayToSection (H K) (planeY K i) (originalCoblePlaneChartSextic K i)) := by
  let b := x K i
  let d := planeY K i
  have e : b=d := originalCobleDVRPlaneGradedCut_coordinate K i
  let hx' : b∈H K 1 :=
    (originalCobleDVRPlaneGradedCut K).map_mem (MvPolynomial.isHomogeneous_X _ _)
  let hd : d∈H K 1 := planeY_grade K i
  let u := (eqToHom (congrArg (B K) e).symm).op
  have hU : ((B K d)) ≤ B K b := (congrArg (B K) e).symm.le
  have he : u = (homOfLE hU).op := Subsingleton.elim _ _
  have hmap : (Standard K).presheaf.map u ≫ g.appLE (B K d) U hy =
      g.appLE (B K b) U hx := by
    exact (congrArg (fun F => (Standard K).presheaf.map F ≫ g.appLE (B K d) U hy) he).trans
      (g.map_appLE hy (homOfLE hU).op)
  change g.appLE (B K b) U hx (fs K b hx') = g.appLE (B K d) U hy (fs K d hd)
  exact (ConcreteCategory.congr_hom hmap (fs K b hx')).symm.trans
    (congrArg (g.appLE (B K d) U hy) (same_old_six_fraction K b d hx' hd e))

end EPIPaperISexticProj.E0AlgebraicSpecialization
