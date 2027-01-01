import EPIPaperISexticOriginalCobleDVRWholeOldFibre

/-! Source reconstruction of the actual selected-chart coefficient comparison.
The input d is a section of grade one of the same original relative marked Rees
algebra. It is not an alternative model of the original glued first family. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization BiranII
open EPIPaperI.CriticalActualRelativeTenMarkCenter (Plane center)
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
local notation "DvrCoefficients" => PowerSeries K
local notation "A" => Plane K
local notation "J" => center (originalCobleDVRMarkedArc K v)
local notation "T" => reesAlgebra J
local notation "G" => reesAlgebra.grade J
local notation "Y" => originalCobleDVRFirstGlued K v
local notation "p" => originalCobleDVRFirstCoefficientProjection K v
local notation "j" => originalCobleDVRFirstLeft K v

/-- The actual native chart map, followed by the genuine glued left arm. -/
def recoveredCobleDVRNativeSelectedChart (d : T) (hd : d ∈ G 1) :
    Spec (CommRingCat.of (HomogeneousLocalization.Away G d)) ⟶ Y :=
  Proj.awayι G d hd Nat.zero_lt_one ≫ j

/-- The strict AwayCut coefficient map, composed with the original DVR
coefficient inclusion into the marked affine plane. -/
def recoveredCobleDVRNativeSelectedChartCoeff (d : T) :
    DvrCoefficients →+* HomogeneousLocalization.Away G d :=
  (originalCobleDVRReesAwayCoeff K v d).comp (MvPolynomial.C : DvrCoefficients →+* A)

private theorem recoveredDVRLeft_over_coeff :
    j ≫ p = originalCobleDVRLeftProjection K v ≫
      Spec.map (CommRingCat.ofHom (MvPolynomial.C : DvrCoefficients →+* A)) := by
  let c := Proj.toSpecCoeff (R := DvrCoefficients) (originalCobleDVRPlaneGrading K)
  let q := originalCobleDVRLeftProjection K v
  let a := originalCobleDVRPlaneParameterization K
  let π := originalCobleDVRFirstProjection K v
  have h : j ≫ π = q ≫ a := (originalCobleDVRFirstLeft_cartesian K v).w.symm
  change j ≫ (π ≫ c) = _
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun b => b ≫ c) h).trans
      ((Category.assoc _ _ _).trans
        (congrArg (fun b => q ≫ b) (originalCobleDVRPlaneParameterization_over_base K))))

private theorem recoveredDVRLeftProjection_eq_toSpecCoeff :
    originalCobleDVRLeftProjection K v = Proj.toSpecCoeff (R := A) G := by
  have h : (reesAlgebra.gradeZeroEquiv J).toRingHom = algebraMap A (G 0) :=
    RingHom.ext (reesAlgebra.gradeZeroEquiv_apply J)
  change Proj.toSpecZero G ≫ Spec.map (CommRingCat.ofHom (reesAlgebra.gradeZeroEquiv J).toRingHom) =
    Proj.toSpecZero G ≫ Spec.map (CommRingCat.ofHom (algebraMap A (G 0)))
  rw [h]

theorem recoveredCobleDVRNativeSelectedChart_over_coeff (d : T) (hd : d ∈ G 1) :
    recoveredCobleDVRNativeSelectedChart K v d hd ≫ p =
      Spec.map (CommRingCat.ofHom (recoveredCobleDVRNativeSelectedChartCoeff K v d)) := by
  let b := Proj.awayι G d hd Nat.zero_lt_one
  let q := originalCobleDVRLeftProjection K v
  let f := (MvPolynomial.C : DvrCoefficients →+* A)
  let g := originalCobleDVRReesAwayCoeff K v d
  have hq : b ≫ q = Spec.map (CommRingCat.ofHom g) := by
    rw [show q = Proj.toSpecCoeff (R := A) G from recoveredDVRLeftProjection_eq_toSpecCoeff K v]
    exact Proj.awayι_toSpecCoeff G hd Nat.zero_lt_one
  change (b ≫ j) ≫ p = Spec.map (CommRingCat.ofHom (g.comp f))
  calc
    _ = b ≫ (j ≫ p) := Category.assoc _ _ _
    _ = b ≫ (q ≫ Spec.map (CommRingCat.ofHom f)) :=
      congrArg (fun t => b ≫ t) (recoveredDVRLeft_over_coeff K v)
    _ = (b ≫ q) ≫ Spec.map (CommRingCat.ofHom f) := (Category.assoc _ _ _).symm
    _ = Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom f) :=
      congrArg (fun t => t ≫ Spec.map (CommRingCat.ofHom f)) hq
    _ = _ := by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

end EPIPaperISexticProj.E0AlgebraicSpecialization
