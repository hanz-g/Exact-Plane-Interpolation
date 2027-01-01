import EPIPaperISexticOriginalCobleDVRFirstAffineFixedSexticOldReduction
import EPIPaperISexticOriginalCobleDVRSecondCenterFixedSexticPair

/-! The same fixed, relative, homogeneous Coble sextic has its literal
degree-six change on each common actual first-family affine. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev π := originalCobleDVRFirstProjection K v
private abbrev P := originalCobleDVRPlane K
private abbrev D (i : Fin 3) := Proj.basicOpen (originalCobleDVRPlaneGrading K) (MvPolynomial.X i)

def originalCobleDVRFirstAffineFixedSexticRatio
    (i j : Fin 3) (U : (Y K v).affineOpens) (V : (P K).Opens)
    (hj : V ≤ D K j) (hU : U.val ≤ (π K v) ⁻¹ᵁ V) : Γ(Y K v,U.val) :=
  (π K v).appLE V U.val hU (originalCobleDVRPlaneRatioOnActualSubopen K j i V hj)

theorem originalCobleDVRFirstAffine_fixed_sextic_overlap_coefficients
    (i j : Fin 3) (U : (Y K v).affineOpens) (V : (P K).Opens)
    (hi : V ≤ D K i) (hj : V ≤ D K j) (hU : U.val ≤ (π K v) ⁻¹ᵁ V) :
    let Fi := originalCobleDVRFirstFixedSexticOnAffine K v i U V hi hU
    let Fj := originalCobleDVRFirstFixedSexticOnAffine K v j U V hj hU
    let r := originalCobleDVRFirstAffineFixedSexticRatio K v i j U V hj hU
    Fj = r^6*Fi := by
  let f := ((π K v).appLE V U.val hU).hom
  let Fi := originalCobleDVRPlaneSexticOnActualSubopen K i V hi
  let Fj := originalCobleDVRPlaneSexticOnActualSubopen K j V hj
  let r := originalCobleDVRPlaneRatioOnActualSubopen K j i V hj
  change f Fj=(f r)^6*f Fi
  calc
    _ = f (r^6*Fi) := congrArg f (originalCobleDVRPlaneFixedSextic_actual_overlap K i j V hi hj)
    _ = _ := (map_mul f _ _).trans (congrArg (fun q => q*f Fi) (map_pow f r 6))

theorem originalCobleDVRFirstAffine_fixed_sextic_independent_of_relative_subopen
    (i : Fin 3) (U : (Y K v).affineOpens) (V : (P K).Opens)
    (hi : V ≤ D K i) (hU : U.val ≤ (π K v) ⁻¹ᵁ V) :
    originalCobleDVRFirstFixedSexticOnAffine K v i U V hi hU =
      originalCobleDVRFirstFixedSexticOnAffine K v i U (D K i) le_rfl
        (hU.trans ((π K v).preimage_mono hi)) := by
  let X : MvPolynomial (Fin 3) (PowerSeries K) := MvPolynomial.X i
  let F := Proj.awayToSection (originalCobleDVRPlaneGrading K) X (originalCobleDVRPlaneFixedSexticFraction K i)
  let p := π K v
  have h : (P K).presheaf.map (homOfLE hi).op ≫ p.appLE V U.val hU =
      p.appLE (D K i) U.val (hU.trans (p.preimage_mono hi)) :=
    p.map_appLE hU (homOfLE hi).op
  have hId : (P K).presheaf.map (homOfLE (le_rfl : D K i ≤ D K i)).op F = F := by
    have hHom : (homOfLE (le_rfl : D K i ≤ D K i)).op = 𝟙 (op (D K i)) :=
      Subsingleton.elim _ _
    exact (ConcreteCategory.congr_hom (congrArg (P K).presheaf.map hHom) F).trans
      (ConcreteCategory.congr_hom ((P K).presheaf.map_id (op (D K i))) F)
  exact (ConcreteCategory.congr_hom h F).trans
    (congrArg (p.appLE (D K i) U.val (hU.trans (p.preimage_mono hi))) hId.symm)

end EPIPaperISexticProj.E0AlgebraicSpecialization
