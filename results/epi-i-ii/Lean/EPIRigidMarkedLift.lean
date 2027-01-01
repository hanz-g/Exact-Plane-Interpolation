import EPILiftAllEquations
import EPIRigidSurjective

/-! In rank one, no compatibility of a chosen identification of the two
central lines is needed. Constants of the base field lift. -/
namespace EPI.Incidence.Coble.Hartogs
open AlgebraicGeometry CategoryTheory Opposite
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProjectiveFormsFatPointJets
open ProjectiveMarks BlowCenter BlowBase AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Marked hiding X
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open Bridge Seam Transverse EPI.Incidence.Coble.Normal Smoothing MarkedSlice
open EPI.ActualNormalConnecting
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
attribute [local instance] Hartogs.over
variable {K : Type u} [Field K] {v : Ten → K × K} (w : Motion K)

variable (e : Function.Injective v)
    (j : Surface (coordinates v) ⟶ Surface (coordinates (movingSites v w)))
    (p : down (coordinates v) ≫ planeMap (residue K) =
      j ≫ down (coordinates (movingSites v w)))

include p in
theorem lift_constants (x : K) :
    ∃ b : Γ(Surface (coordinates (movingSites v w)),⊤),
      j.appTop b = baseRingToGlobalSections K (Surface (coordinates v)) x := by
  have q : j ≫ BlowCenter.family (coordinates (movingSites v w)) =
      BlowCenter.family (coordinates v) ≫ PlaneBase.ofRing (residue K) := by
    unfold BlowCenter.family
    rw [← Category.assoc,← p,Category.assoc,(plane_square (residue K)).w,Category.assoc]
  exact ⟨_,scalar_res (residue K) j _ _ q (liftK K x)⟩

include e p in
theorem rigid_lift_iff {a : Div} {M : (Surface (coordinates v)).Modules}
    (C : Realized K M)
    (u : M ≅ (pullback j).obj (strict (movingSites v w) a)) :
    (∃ r : Γ(strict (movingSites v w) a,⊤),
      j.pullbackSections (strict (movingSites v w) a) ⊤ r =
        ((pullback j).obj (strict (movingSites v w) a)).unitHomEquivTop
          (C.equationArrow ≫ u.hom)) ↔
    ∀ f ∈ sections v a, Normal.Lift v a f w := by
  rw [← lift_sections w e j p]
  exact ⟨extends_all j u C (lift_constants w j p),fun h => h _⟩

end
end EPI.Incidence.Coble.Hartogs
