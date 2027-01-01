import BiranIIExtendGrid
import BiranIIAffineJets

/-! Ordinary affine coordinate algebra realized faithfully by
polynomial functions. The no-zero-divisor proof works on any
infinite ground field. -/
namespace BiranII
noncomputable section
variable {K : Type*} [Field K]

def planeRing (K : Type*) [Field K] : Subalgebra K (K × K → K) where
  carrier := {f | finitePlane f}
  mul_mem' := finite_plane_mul
  add_mem' := finite_plane_add
  algebraMap_mem' := fun a => finite_const a

def affineEvaluation (p : K × K) : planeRing K →ₐ[K] K :=
  (Pi.evalAlgHom K (fun _ : K × K => K) p).comp (planeRing K).val

def yMinus (b : K) : planeRing K := ⟨horizontal b,horizontal_finite b⟩

def xMinus (a : K) : planeRing K :=
  ⟨fun p => p.1-a,finite_plane_sub
    (show finitePlane (fun p : K × K => p.1) by simpa using finite_monomial (1:K) 1 0)
    (finite_const a)⟩

theorem y_ne (b : K) : yMinus b ≠ 0 := by
  intro e
  have h : (b+1)-b = (0:K) := congrArg (affineEvaluation (0,b+1)) e
  simp at h

theorem x_ne (a : K) : xMinus a ≠ 0 := by
  intro e
  have h : (a+1)-a = (0:K) := congrArg (affineEvaluation (a+1,0)) e
  simp at h

theorem domain_plane [Infinite K] : IsDomain (planeRing K) := by
  have : NoZeroDivisors (planeRing K) := by
    constructor
    intro a b h
    by_cases e : b = 0
    · exact Or.inr e
    left
    apply Subtype.ext
    refine cancel_finite_plane a.property finite_plane_zero b.property ?_ ?_
    · by_contra! hz
      exact e (Subtype.ext (funext hz))
    change a.val * b.val = (0 : K × K → K) * b.val
    rw [zero_mul]
    exact congrArg Subtype.val h
  exact NoZeroDivisors.to_isDomain _

end
end BiranII
