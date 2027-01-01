import BiranIIActualOriginalCollisionPropositionFiveThreePath
namespace BiranII.NativeOriginalCollisionPropositionFiveThreePath.Literal
open AlgebraicGeometry CategoryTheory Scheme.Modules Module LinearMap
open NativeOriginalCollisionAllDegree NativeOrderedSchemePower NativeOrderedDistinctConfiguration
open NativeClosedLineDiagram NativeWeightedLineKernel NativePushforwardGlobalSectionsCokernel
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u

theorem literal_original_proposition_five_three_path_rank
    {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] [Uncountable k]
    {Y : Scheme.{u}} [IsIntegral Y] [Y.Over (Spec (CommRingCat.of k))]
    [SmoothOfRelativeDimension 2 (Y ↘ Spec (CommRingCat.of k))]
    [IsProper (Y ↘ Spec (CommRingCat.of k))]
    (M : Y.Modules) (hM : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y M)
    (V : Submodule k Γ(M,⊤)) [FiniteDimensional k V]
    {I : Type u} [Fintype I] [DecidableEq I]
    (m : I → (Spec (CommRingCat.of k) ⟶ Y))
    (hm : ∀ i, m i ≫ (Y ↘ Spec (CommRingCat.of k)) = 𝟙 (Spec (CommRingCat.of k)))
    (distinct : Function.Injective (fun i => m i (⊥ : PrimeSpectrum k)))
    {C : I → Type u} [∀ i, Fintype (C i)]
    (n : ∀ i,C i → ℕ) (p : ∀ i,C i → k × k) (hp : ∀ i, Function.Injective (p i))
    (α : ℕ → I → ℕ) (A : ℕ → Finset I) (N : ℕ)
    (h0 : α 0 = fun _ => 0)
    (hStep : ∀ t < N, α (t+1) = fun i => if i ∈ A t then α t i+1 else α t i)
    (hActive : ∀ t < N, (A t).Nonempty)
    (hEnd : (⨅ i, ker ((nativeActualGroundSectionsMap k
      (nativePushPullLineUnit ((m i).ker^α N i).subschemeι M)).comp V.subtype) : Submodule k V) = ⊥)
    (hTail : ∀ i j, α N i ≤ j →
      finrank k (range (atSites (n i) (p i) (j+1))) -
        finrank k (range (atSites (n i) (p i) j)) = 0) :
    let π := Y ↘ Spec (CommRingCat.of k)
    let s := Fintype.card (Σ i,C i)
    let h (a : I → ℕ) := finrank k (⨅ i, ker ((nativeActualGroundSectionsMap k
      (nativePushPullLineUnit ((m i).ker^a i).subschemeι M)).comp V.subtype) : Submodule k V)
    let c (i : I) (j : ℕ) := finrank k (range (atSites (n i) (p i) (j+1))) -
      finrank k (range (atSites (n i) (p i) j))
    ∃ r : ℕ → ℕ,
      (∀ t,
        let value (J : Finset (A t)) : ℤ :=
          (h (α t) : ℤ) -
            h (fun i => if i ∈ J.map ⟨Subtype.val,Subtype.val_injective⟩ then α t i+1 else α t i) +
            ∑ i ∈ Finset.univ \ J, (c i.val (α t i.val) : ℤ)
        (∀ J : Finset (A t), (r t : ℤ) ≤ value J) ∧ ∃ J : Finset (A t), value J = r t) ∧
      ∃ G : (orderedPower π s).Opens,
        Dense (G : Set (orderedPower π s)) ∧
        Dense ((orderedDistinctOpen π s).ι ⁻¹' (G : Set (orderedPower π s))) ∧
        ∀ (t : Spec (CommRingCat.of k) ⟶ orderedPower π s)
          (_ht : t ≫ orderedGround π s = 𝟙 (Spec (CommRingCat.of k)))
          (x : Spec (CommRingCat.of k)), t x ∈ G →
          let m' (z : Σ i,C i) := t ≫ orderedProjection π s (Fintype.equivFin (Σ i,C i) z)
          let D := (nativeGroundWeightedTupleEval k (Finset.univ : Finset (Σ i,C i))
            (fun z => (m' z).ker) (fun z => n z.1 z.2) M).comp V.subtype
          let W := ∀ z : (Finset.univ : Finset (Σ i,C i)),
            Γ(nativePushPullLine ((m' z.val).ker^n z.val.1 z.val.2).subschemeι M,⊤)
          let K := ∑ i ∈ Finset.range N, ((h (α i) : ℤ)-h (α (i+1))-r i)
          let H := ∑ i ∈ Finset.range N, (((∑ j : A i,c j.val (α i j.val) : ℕ) : ℤ)-r i)
          Module.Finite k W ∧ finrank k W = jetLength (fun z : Σ i,C i => n z.1 z.2) ∧
            (∑ i ∈ Finset.range N,r i) ≤ finrank k (range D) ∧
            (finrank k (ker D) : ℤ) ≤ K ∧ (finrank k (W ⧸ range D) : ℤ) ≤ H ∧
            K - finrank k (ker D) = H - finrank k (W ⧸ range D) ∧
            K - finrank k (ker D) = (finrank k (range D) : ℤ) - (∑ i ∈ Finset.range N,r i : ℕ) :=
  actual_original_proposition_five_three_path_rank M hM V m hm distinct n p hp α A N
    h0 hStep hActive hEnd hTail

end
end BiranII.NativeOriginalCollisionPropositionFiveThreePath.Literal
