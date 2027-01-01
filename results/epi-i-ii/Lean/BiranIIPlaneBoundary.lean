import BiranIIAffineJets
import BiranIIPencilDegree
import BiranIIBubbleCokernel

/-! The two large opens are the inverse image of the affine plane
and the complement of the exceptional fibres. Their intersection
is a punctured affine plane. For the latter open, clearing a
denominator supported on horizontal lines through the marks is
harmless. -/
namespace BiranII
open Polynomial LinearMap
noncomputable section
variable {K ι : Type*} [Field K] [Infinite K]
  (n : ι → ℕ) (q : ι → K × K) (k : ℕ)

def atInfinity (K : Type*) [Field K] (k : ℕ) : Submodule K (affineFunctions K) :=
  (range (polynomialValues K (k+1))).comap (affineFunctions K).subtype

omit [Infinite K] in
theorem infinity_iff [CharZero K] (f : affineFunctions K) :
    f ∈ atInfinity K k ↔ ∃ P : K[X], P ≠ 0 ∧
      degreeAtMost (k+P.natDegree) (f.val * fun z => P.eval z.2) := by
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨1,one_ne_zero,?_⟩
    simp only [natDegree_one,Nat.add_zero,eval_one]
    change degreeAtMost k (f.val * 1)
    rw [mul_one]
    exact ⟨c,hc⟩
  rintro ⟨P,hp,h⟩
  exact remove_denominator f.property P hp h

def affineFat : Submodule K (affineFunctions K) := ker (affineJets n q)

theorem affine_fat_iff (f : affineFunctions K) :
    f ∈ affineFat n q ↔ ∀ i, vanishes (n i) (q i) f.val := by
  rcases f with ⟨g,d,c,rfl⟩
  change affineJets n q (polynomialLift c) = 0 ↔ _
  rw [affine_jets_of,site_zero_iff]

abbrev planeCechOne := affineFunctions K ⧸ (affineFat n q ⊔ atInfinity K k)

theorem image_infinity :
    (atInfinity K k).map (affineJets n q) = range (atSites n q (k+1)) := by
  ext z
  constructor
  · rintro ⟨f,⟨c,hc⟩,rfl⟩
    have e : polynomialLift c = f := Subtype.ext hc
    exact ⟨c,(affine_jets_of n q c).symm.trans (congrArg _ e)⟩
  rintro ⟨c,rfl⟩
  exact ⟨_,⟨c,rfl⟩,affine_jets_of n q c⟩

end
end BiranII
