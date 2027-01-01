import BiranIIActualOriginalPropositionFiveOne

namespace BiranII.NativeOriginalCollisionAllDegree.Literal
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules Module LinearMap
open NativeClosedLineDiagram NativeWeightedLineKernel NativePushforwardGlobalSectionsCokernel
open NativeOrderedSchemePower NativeOrderedDistinctConfiguration
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u

theorem literal_original_proposition_five_one
    {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] [Uncountable k]
    {Y : Scheme.{u}} [IsIntegral Y] [Y.Over (Spec (CommRingCat.of k))]
    [SmoothOfRelativeDimension 2 (Y ↘ Spec (CommRingCat.of k))]
    [IsProper (Y ↘ Spec (CommRingCat.of k))]
    (M : Y.Modules) (hM : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y M)
    (m : Spec (CommRingCat.of k) ⟶ Y)
    (hm : m ≫ (Y ↘ Spec (CommRingCat.of k)) = 𝟙 (Spec (CommRingCat.of k)))
    (V : Submodule k Γ(M,⊤)) [FiniteDimensional k V]
    {I : Type u} [Fintype I] (n : I → ℕ) (p : I → k × k) (hp : Function.Injective p) :
    let π := Y ↘ Spec (CommRingCat.of k)
    let flag (j : ℕ) := ker ((nativeActualGroundSectionsMap k
      (nativePushPullLineUnit (m.ker^j).subschemeι M)).comp V.subtype)
    let h (j : ℕ) := finrank k (flag j) - finrank k (flag (j+1))
    let c (j : ℕ) := finrank k (range (atSites n p (j+1))) - finrank k (range (atSites n p j))
    let N := Fintype.card I
    ∃ s : ℕ, (∀ j ≥ s, h j = 0 ∧ c j = 0) ∧
      (∑ j ∈ Finset.range s,h j) = finrank k V ∧
      (∑ j ∈ Finset.range s,c j) = jetLength n ∧
      ∃ G : (orderedPower π N).Opens,
        Dense (G : Set (orderedPower π N)) ∧
        Dense ((orderedDistinctOpen π N).ι ⁻¹' (G : Set (orderedPower π N))) ∧
        ∀ (t : Spec (CommRingCat.of k) ⟶ orderedPower π N)
          (_ht : t ≫ orderedGround π N = 𝟙 (Spec (CommRingCat.of k)))
          (x : Spec (CommRingCat.of k)), t x ∈ G →
          let m' (i : I) := t ≫ orderedProjection π N (Fintype.equivFin I i)
          let D := (nativeGroundWeightedTupleEval k (Finset.univ : Finset I) (fun i => (m' i).ker) n M).comp V.subtype
          let W := ∀ i : (Finset.univ : Finset I), Γ(nativePushPullLine ((m' i.val).ker^n i.val).subschemeι M,⊤)
          let K := ∑ j ∈ Finset.range s, (h j-c j)
          let C := ∑ j ∈ Finset.range s, (c j-h j)
          Module.Finite k W ∧ finrank k W = jetLength n ∧
            finrank k (ker D) ≤ K ∧ finrank k (W ⧸ range D) ≤ C ∧
            K - finrank k (ker D) = C - finrank k (W ⧸ range D) ∧
            K - finrank k (ker D) = finrank k (range D) - ∑ j ∈ Finset.range s, min (h j) (c j) ∧
            ((∀ j < s, h j ≤ c j) ∨ (∀ j < s, c j ≤ h j) →
              finrank k (range D) = min (finrank k V) (finrank k W)) :=
  actual_original_proposition_five_one M hM m hm V n p hp

end
end BiranII.NativeOriginalCollisionAllDegree.Literal
