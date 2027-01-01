import BiranIINativeRetainedPlaneTwistAction

/-! The actual positive twist of the retained plane has its standard
native cofinal rank-one frames, using all three actual degree-one
opens rather than an assumed frame on a chosen affine chart. -/
namespace BiranII.NativeRetainedPlaneTwistCofinal
open AlgebraicGeometry CategoryTheory EPI.ActualOpenDualFrame EPI.ActualNativeFrameTransport
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]
local notation "G" => (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)

theorem actual_retained_plane_positive_twist_has_cofinal_frames
    (n : ℕ) : HasNativeCofinalFrames (Proj.twistingSheaf G (n : ℤ)) := by
  let xs : Option (Fin 2) → MvPolynomial (Option (Fin 2)) k := MvPolynomial.X
  have hx (i : Option (Fin 2)) : xs i ∈ G 1 := MvPolynomial.X_mem_homogeneousSubmodule i
  have hCov : (⨆ i, Proj.basicOpen G (xs i)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top G xs (MvPolynomial.irrelevant_eq_span_X (Option (Fin 2)) k).le
  exact proj_hasNativeCofinalFrames xs hx hCov (n : ℤ)

end
end BiranII.NativeRetainedPlaneTwistCofinal
