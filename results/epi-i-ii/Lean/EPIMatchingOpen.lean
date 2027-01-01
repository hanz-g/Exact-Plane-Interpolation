import EPIMatchingAdditionalRows
import EPIRegularCoefficientOperations

/-! The least dimension of the matching space is attained throughout a principal open. -/
namespace EPI.Incidence.Coble.TwoWeights.Matching
noncomputable section
set_option autoImplicit false
open LinearMap Module
variable {K X Y Z F G : Type*} [Field K] [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z]
  [AddCommGroup F] [Module K F] [AddCommGroup G] [Module K G]
variable (t : X →ₗ[K] F × G) (p : Y →ₗ[K] F) (q : Z →ₗ[K] G)
  (U : Submodule K Y) (V : Submodule K Z)

variable {L M : Type*} [AddCommMonoid L] [Module K L] [AddCommMonoid M] [Module K M]
  {ι : Type*} (A : (ι → K) → Y →ₗ[K] L) (B : (ι → K) → Z →ₗ[K] M)
open EPI.VaryingRows MvPolynomial

def cost (x : ι → K) :=
  finrank K (solutions t p q (U ⊓ ker (A x)) (V ⊓ ker (B x)))

theorem least [FiniteDimensional K X] [FiniteDimensional K U] [FiniteDimensional K V]
    (r : ∀ y, Regular fun x => A x y) (s : ∀ z, Regular fun x => B x z) :
    ∃ P : MvPolynomial ι K, P ≠ 0 ∧
      ∀ x, eval x P ≠ 0 → ∀ y, cost t p q U V A B x ≤ cost t p q U V A B y := by
  let _ : AddCommGroup L := Module.addCommMonoidToAddCommGroup K
  let _ : AddCommGroup M := Module.addCommMonoidToAddCommGroup K
  let g (w : ι → K) := extra t p q U V (A w) (B w)
  have e (w : ι → K) : cost t p q U V A B w = finrank K (ker (g w)) :=
    (extra_dimension _ _ _ _ _ _ _).symm
  simp only [e]
  apply least_open g
  intro b
  exact (r b.val.2.1.val).pair (s b.val.2.2.val)

end
end EPI.Incidence.Coble.TwoWeights.Matching
