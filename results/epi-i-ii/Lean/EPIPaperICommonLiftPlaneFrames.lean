import EPIPaperICommonLiftMarkedFrame

/-! Standard projective frames. The same ratio works for every twist, including degree zero. -/
namespace EPI.Incidence.Coble.TwoWeights.Lift
noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Marked hiding X
open ProjectiveMarks BlowCenter Hartogs BinaryFrame Bridge
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeTwistFrame
open EPIPaperI.CriticalOriginalProperAmbientH0FatPointJets
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open Proj.twistingSheaf
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {R : Type u} [CommRing R] {d : ℕ}


abbrev face (R : Type u) [CommRing R] (i : Fin 3) :=
  Proj.basicOpen (planeGrading R) (MvPolynomial.X i)

def coordinateFrame (R : Type u) [CommRing R] (i : Fin 3) (d : ℕ) :
    LineFrame (Twist R (d : ℤ)) (face R i) where
  section₀ := chartGenerator (d : ℤ) _ (ProjCoordinates.lin R i) _ le_rfl
  frame V j := (chartSectionsLinearEquiv (d : ℤ) _ (ProjCoordinates.lin R i) V j.le).bijective

theorem read_frame (F : planeGrading R d) :
    (Twist R (d : ℤ)).presheaf.map (face R 0).leTop.op (originalAmbientFormsEquiv R d F) =
      planeRing R (Hartogs.value F) • (coordinateFrame R 0 d).section₀ := by
  rw [Hartogs.value,plane_scalar]
  exact toTwistingSheaf_eq_smul_chartGenerator _ F (xZero_degree R)

def ratio (R : Type u) [CommRing R] (i : Fin 3) : Γ(PlaneProj R,face R 0) :=
  Proj.awayToSection (planeGrading R) (xZero R)
    (HomogeneousLocalization.Away.mk (planeGrading R) (xZero_degree R) 1 (MvPolynomial.X i)
      (ProjCoordinates.lin R i))

theorem change_plane (i : Fin 3) (d : ℕ) {U : (PlaneProj R).Opens}
    (p : U ⟶ face R 0) (q : U ⟶ face R i) :
    ((coordinateFrame R i d).restrict q).section₀ =
      (baseMap p (ratio R i)) ^ d • ((coordinateFrame R 0 d).restrict p).section₀ :=
  chartGenerator_transition d (xZero_degree R) (ProjCoordinates.lin R i) U p.le q.le

end
end EPI.Incidence.Coble.TwoWeights.Lift
