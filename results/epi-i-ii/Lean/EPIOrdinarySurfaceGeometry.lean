import EPIOrdinaryCentre
import EPIRegularCentreCohomology
import TauCeti.AlgebraicGeometry.Blowup.Ample
import TauCeti.AlgebraicGeometry.Blowup.Modification
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Dimension
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpectrum
import BiranIINativeStandardProjectivePlaneIntegral
import EPI.SeamRadialChartSmooth

/-! Geometry of the same surface as the section test, over an arbitrary field. -/
namespace EPI.Incidence.Coble.CentreCohomology
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
open EPI.Incidence.Marked hiding X
open ProjectiveMarks BlowCenter
open BiranII.NativeStandardProjectivePlaneIntegral
open scoped AlgebraicGeometry nonZeroDivisors
noncomputable section
set_option autoImplicit false
universe u
variable {X : Scheme.{u}} {I : X.IdealSheafData}

theorem proper_support [IsIntegral X] (p : Pairs I) : I.support ≠ ⊤ := by
  intro h
  obtain rfl := support_eq_top_iff.mp h
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have t := p x
  rw [stalkIdeal_bot] at t
  rcases t with e|⟨a,b,e,_,r⟩
  · exact bot_ne_top e
  · have w : b ∈ Ideal.span ({a,b} : Set (X.presheaf.stalk x)) :=
      Ideal.subset_span (by simp)
    rw [e,Ideal.mem_bot] at w
    exact nonZeroDivisors.ne_zero r w

variable {K : Type u} [Field K] {W : Ten → Fin 2 → K}
attribute [local instance] MvPolynomial.gradedAlgebra

theorem integral (d : Separated W) : IsIntegral (Surface W) := by
  have : IsIntegral (Plane K) := actual_native_coordinate_projective_space_integral (0 : Fin 3)
  exact isIntegral_blowup (proper_support (plane_pairs d))

theorem dimension (d : Separated W) : topologicalKrullDim (Surface W) = 2 := by
  have := integral d
  have := RadialChart.surface_smooth d
  exact topologicalKrullDim_eq_of_smoothOfRelativeDimension (family W) (n := 2)

end
end EPI.Incidence.Coble.CentreCohomology
