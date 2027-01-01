import EPIPaperISexticOriginalCobleMarkedTestOpens
import EPIPaperISexticOriginalPlanePuncturedVanishing

/-! The original ten E₀ centers removed from the original sextic plane.
This concerns the actual complement, not the entire plane or the old
transform's twisted line bundle. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
attribute [local instance] MvPolynomial.gradedAlgebra

theorem originalCobleMarkedComplement_negative_zero
    (n : ℤ) (hn : n < 0)
    (s : Γ(Proj.twistingSheaf (planeGrade K) n, originalCobleMarkedPlaneComplement K)) : s = 0 := by
  let a : ActualE0PairIndex → K := fun i => originalCobleMarkedPlaneCoordinate K i 0
  let b : ActualE0PairIndex → K := fun i => originalCobleMarkedPlaneCoordinate K i 1
  have hF : Proj.basicOpen (planeGrade K) (originalPlanePunctureProduct K 1 a) ≤
      originalCobleMarkedPlaneComplement K := originalCobleMarkedTestOpen_le_complement K 0
  have hG : Proj.basicOpen (planeGrade K) (originalPlanePunctureProduct K 2 b) ≤
      originalCobleMarkedPlaneComplement K := originalCobleMarkedTestOpen_le_complement K 1
  exact originalPlanePunctured_negative_zero K a b n hn hF hG s

end EPIPaperISexticProj.E0AlgebraicSpecialization
