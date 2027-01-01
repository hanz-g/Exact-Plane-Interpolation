import EPIPaperIScalarElevenLifts

/-! Two units for the two quadratic pencils and one for the initial system can always be used in all later degrees. This avoids taking a square root in the coefficient field. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace
open TauCeti Hartogs Scheme.IdealSheafData
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open EPI.Elliptic EPI.Elliptic.Scalar
open scoped AlgebraicGeometry
universe u
variable {X : Scheme.{u}} {m : ℕ} {M L P : InvertibleSheaf X}
    {K : Type u} [Field K] [X.Over (Spec (.of K))]
    {I : X.IdealSheafData} (c : LineAtlas K I P M L)
attribute [local instance] openAlgebra

variable {U : X.Opens} {T : X.Modules} {r : ℕ}

open EPI.Elliptic.ProductTest EPI.Elliptic.TateLine
open scoped Pointwise
variable {i j x d N : ℕ} {S : Type*} [Field S] [Algebra K S]
local notation "PS" => PowerSeries S
local notation "X₀" => PowerSeries.X
variable {φ : PowerSeries S →ₐ[S] PowerSeries S}

theorem independent_frames (l : X₀ ∣ φ X₀) (k : φ X₀ ∣ X₀) (s t w : PSˣ) (d : ℕ) :
    ∃ u : FrameUnits S, u.φ = φ ∧ u.quadratic 0 = s.val ∧ u.quadratic 1 = t.val ∧
      u.factor d 0 = w.val := by
  let u : FrameUnits S := ⟨φ,l,k,s,t/s,w/s^(d/2)⟩
  refine ⟨u,rfl,by simp [FrameUnits.quadratic,u],?_,?_⟩
  · rw [FrameUnits.quadratic,pow_one]
    exact congrArg Units.val (show s * (t/s) = t by rw [mul_comm,div_mul_cancel])
  · rw [FrameUnits.factor,pow_zero,mul_one]
    exact congrArg Units.val (div_mul_cancel w (s^(d/2)))

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
