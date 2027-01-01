import EPI.SeamMarkedPlaneCoefficients

/-! The two ends of each section give the prescribed special and geometric generic positions. -/
namespace EPI.Incidence.Coble.ProjectiveMarks
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.ProjCoordinates EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked hiding X
universe u
open EPIOneMarkedRees EPI.PolynomialJet EPI.Incidence.Coble.Cusp Image
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.Normal
variable {K : Type u} [Field K] {e : FieldOfDefinition →+* K}
variable {v₀ : Ten → Geometric K × Geometric K} {q s : H 2 (Geometric K)}
variable {Y : FastContacts.Family e v₀ q} {V : LocalDisk.Cover Y s}
variable {W₀ : Ten → Fin 2 → PowerSeries K}
theorem reduce (m : ReesChange.MarkChanges V W₀) (j : Ten) :
    Spec.map (CommRingCat.ofHom PowerSeries.constantCoeff) ≫ markedPoint (W₀ j) =
      pointOver PowerSeries.constantCoeff (markCoordinate (site (point e) j)) := by
  rw [pull_section,(m.marks j).1]

theorem generic (m : ReesChange.MarkChanges V W₀) (j : Ten) :
    Spec.map (CommRingCat.ofHom (genericMap K)) ≫ markedPoint (W₀ j) =
      pointOver (genericMap K) (markCoordinate (v₀ j)) := by
  rw [pull_section,(m.marks j).2]

theorem arc_noetherian (K : Type u) [Field K] :
    IsLocallyNoetherian (Plane (PowerSeries K)) :=
  plane_noetherian _

end
end EPI.Incidence.Coble.ProjectiveMarks
