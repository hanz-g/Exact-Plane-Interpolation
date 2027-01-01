import BiranIIJointOrdinaryRational
import TauCeti.AlgebraicGeometry.Blowup.Point.Smooth

/-! Smoothness after blowing up any rational section of a smooth separated surface. -/
namespace BiranII.JointOrdinary
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u w
variable {k : Type u} [Field k] {X Y : Scheme.{u}}
variable {ι : Type w} [Fintype ι]

theorem smooth_point (π : Y ⟶ Spec (.of k)) [IsSeparated π] [SmoothOfRelativeDimension 2 π]
    (m : Spec (.of k) ⟶ Y) (a : m ≫ π = 𝟙 _) :
    SmoothOfRelativeDimension 2 (m.ker.blowupToBase ≫ π) := by
  obtain ⟨hx,hf,he⟩ := rational_point π m a (⊥ : PrimeSpectrum k)
  rw [he]
  exact Scheme.Hom.smoothOfRelativeDimension_blowupToBase_comp_of_closedPoint π hx

end
end BiranII.JointOrdinary
