import EPIStrictOrderIff
import EPI.SmoothTests

/-! Keep the actual base-ring action on both spaces of global sections. -/
namespace EPI.Incidence.Coble.Hartogs
open AlgebraicGeometry CategoryTheory Opposite
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProjectiveFormsFatPointJets
open ProjectiveMarks BlowCenter BlowBase AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Marked hiding X
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open Bridge Seam Transverse EPI.Incidence.Coble.Normal Smoothing MarkedSlice
open MonoidalCategory
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {R : Type u} [CommRing R] {W : Ten → Fin 2 → R} {b : Ten → R × R}

abbrev over (W : Ten → Fin 2 → R) :
    (Surface W).Over (Spec (CommRingCat.of R)) := ⟨BlowCenter.family W⟩

attribute [local instance] over

def raiseEquiv (d : Separated W) (n : ℕ) :
    (planeGrading R n) ≃ₗ[R] Γ(upstairs W n,⊤) :=
  LinearEquiv.ofBijective
    { toFun := raised W
      map_add' := by
        intro F G
        unfold raised
        rw [map_add,map_add]
        rfl
      map_smul' := fun c F => raised_smul W c F } (raised_bijective d n)

def forgetLinear (b : Ten → R × R) (a : Div) :
    Γ(strict b a,⊤) →ₗ[R] Γ(upstairs (coordinates b) a.1.toNat,⊤) where
  toFun := (forget b a).app ⊤
  map_add' := map_add ((forget b a).app ⊤).hom
  map_smul' := fun c z =>
    (forget b a).app_smul (scalar _ (BlowCenter.family (coordinates b)) c) z

theorem forget_inj (d : Separated (coordinates b)) (a : Div) :
    Function.Injective (forgetLinear b a) := by
  intro r s h
  have u := (image_iff d (fun _ => 0) _).mp (forget_vanish d _ s)
  exact u.unique h rfl

end
end EPI.Incidence.Coble.Hartogs
