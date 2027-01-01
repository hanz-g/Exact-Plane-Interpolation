import EPIPaperISexticOriginalCobleGammaSignedInsertionTopInjective

/-! The already verified signed insertion on the genuine open-scheme
top is literally the same ambient section map on the original affine
chart. The only transport is the actual image of its top open. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

theorem original_Coble_Gamma_signed_insertion_ambient_app_injective
    (d m : ℕ) (U : (Proj (grade K)).affineOpens) (f : Poly K) (hf : f ∈ grade K 1)
    (hU : U.val ≤ Proj.basicOpen (grade K) f) :
    Function.Injective ((originalCobleGammaP20PowerInsertion K d m).app U.val) := by
  let X := Proj (grade K)
  let T := U.val
  let q := originalCobleGammaP20PowerInsertion K d m
  let V : X.Opens := T.ι ''ᵁ (⊤ : T.toScheme.Opens)
  have hV : Function.Injective (q.app V) :=
    original_Coble_Gamma_signed_insertion_restricted_top_injective K d m U f hf hU
  have e : V = T := T.ι_image_top
  exact Eq.mp (congrArg (fun W : X.Opens => Function.Injective (q.app W)) e) hV

end EPIPaperISexticProj.E0AlgebraicSpecialization
