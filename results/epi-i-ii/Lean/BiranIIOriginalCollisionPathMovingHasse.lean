import BiranIIOriginalCollisionPathFormalBound
import BiranIIOriginalCollisionPathCommonRank
import BiranIIFixedTwistArcFamily

/-! Apply the actual path bound to the same original Hasse jet families
on all labelled clusters. Finite true GL₂ conditions pick one frame
per centre, and the already proved FixedTwist.flatten identifies the
generic kernel with the literal moving Hasse rows on the dependent
sum of the original labels. -/
namespace BiranII.OriginalCollisionPathMovingHasse
open Module LinearMap OriginalCollisionPathTrace OriginalCollisionPathRows
open OriginalCollisionPathStepRank OriginalCollisionPathCommonRank
open OriginalCollisionPathFormalBound OriginalCollisionArbitraryFrameRows
open scoped BigOperators
set_option autoImplicit false
noncomputable section

theorem actual_original_collision_path_moving_Hasse_bound
    {k V I : Type*} [Field k] [CharZero k] [Infinite k] [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {C : I → Type*} [∀ i, Fintype (C i)]
    (L : Type*) [Field L] [Algebra (PowerSeries k) L] [IsFractionRing (PowerSeries k) L]
    (F : I → ∀ j, V →ₗ[k] Layer k j) (n : ∀ i, C i → ℕ) (p : ∀ i, C i → k × k)
    (α : ℕ → I → ℕ) (A : ℕ → Finset I) (N : ℕ)
    (h0 : α 0 = fun _ => 0)
    (hStep : ∀ t < N, α (t+1) = originalCollisionAdvance (α t) (A t)) :
    ∃ r : ℕ → ℕ,
      (∀ t, originalCollisionStepMinimum F (fun i => layerAt (n i) (p i)) (α t) (A t) (r t)) ∧
      generalFrames (fun g : I → (k × k) ≃ₗ[k] (k × k) =>
        (∑ t ∈ Finset.range N,r t) +
          finrank L (ker (genericMap L (FixedTwist.moving n (fun i => (g i).symm ∘ p i) F))) ≤
          finrank k V) := by
  let J := fun i => layerAt (n i) (p i)
  obtain ⟨r,hr,D,hD,hGood⟩ := actual_original_collision_path_same_frame_minima F J α A N
  refine ⟨r,hr,D,hD,?_⟩
  intro g hg
  let B := fun i => collisionBinaryFrame (g i)
  have hEq (t : ℕ) : originalCollisionStepRows F J (α t) (A t)
      (fun i : A t => g i.val) =
      (originalCollisionActiveRows F J B (α t) (A t)).domRestrict
        (originalCollisionPathFlag F (α t)) := by
    apply LinearMap.ext
    intro x
    funext i
    rfl
  have hRank (t : ℕ) (ht : t < N) :
      r t ≤ finrank k (range ((originalCollisionActiveRows F J B (α t) (A t)).domRestrict
        (originalCollisionPathFlag F (α t)))) := by
    rw [← hEq t]
    exact (hGood g hg t ht).ge
  have h := actual_original_collision_formal_path_bound L F J B α A r N h0 hStep hRank
  have hFlat : ker (genericMap L (FixedTwist.moving n (fun i => (g i).symm ∘ p i) F)) =
      ker (genericMap L (FixedTwist.full F J B)) :=
    FixedTwist.flatten n p F B (fun i => (g i).symm) L
      (fun i j => represents_symm (collisionBinaryFrame_represents (g i) j))
  rw [hFlat]
  exact h

end
end BiranII.OriginalCollisionPathMovingHasse
