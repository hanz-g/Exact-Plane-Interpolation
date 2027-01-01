import BiranIIActualOriginalCollisionPropositionFiveThreeFixedTwist
namespace BiranII.NativeOriginalCollisionPropositionFiveThreeFixedTwist.Literal
open AlgebraicGeometry CategoryTheory Scheme.Modules Module LinearMap
open NativeOriginalCollisionPropositionFiveThreePath NativeOriginalCollisionAllDegree
open OriginalCollisionPathTrace OriginalCollisionTwistPathSchedule
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u

theorem literal_original_least_path_bound_le_B
    {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] [Uncountable k]
    {Y : Scheme.{u}} [IsIntegral Y] [Y.Over (Spec (CommRingCat.of k))]
    [SmoothOfRelativeDimension 2 (Y ↘ Spec (CommRingCat.of k))]
    [IsProper (Y ↘ Spec (CommRingCat.of k))]
    (M : Y.Modules) (hM : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y M)
    {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I]
    (m : I → (Spec (CommRingCat.of k) ⟶ Y))
    (hm : ∀ i, m i ≫ (Y ↘ Spec (CommRingCat.of k)) = 𝟙 (Spec (CommRingCat.of k)))
    (distinct : Function.Injective (fun i => m i (⊥ : PrimeSpectrum k)))
    {C : I → Type u} [∀ i, Fintype (C i)]
    (n : ∀ i,C i → ℕ) (p : ∀ i,C i → k × k) (hp : ∀ i, Function.Injective (p i))
    (twist : I → ℕ) :
    let V : Submodule k Γ(M,⊤) := ⊤
    let α := originalCollisionTwistPathOrder twist
    let A := originalCollisionTwistPathActive twist
    let F (J : Finset I) :=
      nativeCollisionActualOuterH M m twist J -
        ∑ i ∈ Finset.univ \ J, ((jetLength (n i) : ℤ)-tri (twist i)) +
        (∑ i ∈ J, (nativeCollisionActualInnerBeta (n i) (p i) (twist i) : ℤ)) +
        ∑ i ∈ Finset.univ \ J, (nativeCollisionActualInnerGamma (n i) (p i) (twist i) : ℤ)
    ∃ b : ℤ, (∀ J, F J ≤ b) ∧ (∃ J, F J = b) ∧
      ∃ N : ℕ, originalCollisionTwistCutoff twist < N ∧ ∃ r : ℕ → ℕ,
        α 0 = (fun _ => 0) ∧
        (∀ t < N, (A t).Nonempty ∧ α (t+1) = fun i => if i ∈ A t then α t i+1 else α t i) ∧
        (∀ t, nativeCollisionPathMinimum M V m n p (α t) (A t) (r t)) ∧
        nativeCollisionPathFlag M V m (α N) = ⊥ ∧
        (∀ i j, α N i ≤ j → actualCollisionInnerGradedSize (n i) (p i) j = 0) ∧
        nativeCollisionPathKernelBound M V m α r N ≤ b := by
  intro V α A F
  obtain ⟨b,hmx,path⟩ := actual_original_proposition_five_three_fixed_twist M hM m hm distinct n p hp twist
  exact ⟨b,hmx.1,hmx.2,path⟩

end
end BiranII.NativeOriginalCollisionPropositionFiveThreeFixedTwist.Literal
