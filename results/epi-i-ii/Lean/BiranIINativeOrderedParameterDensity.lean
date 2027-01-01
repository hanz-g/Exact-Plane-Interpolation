import BiranIINativeOrderedAffineParameterOpen
import BiranIINativeOrderedDistinctConfiguration
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Topology.Maps.Basic

/-! The same actual affine chart product is a dense open of the whole
ordered Cartesian power. Its principal rank-open is dense there and in
the genuine complement of pairwise scheme diagonals. No appeal to the
external product topology on underlying point tuples. -/
namespace BiranII.NativeOrderedParameterDensity
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open BiranII.NativeOrderedSchemePower BiranII.NativeAffineParameterSchemeProduct
open BiranII.NativeAffineMarkParameterRing BiranII.NativeOrderedAffineParameterOpen
open BiranII.NativeOrderedDistinctConfiguration
open scoped AlgebraicGeometry
open BiranII.NativeFiniteOrderedParameterRing BiranII.NativeFiniteOrderedParameterGeometry
set_option autoImplicit false
noncomputable section
universe u

private theorem dense_iInter_finite_of_open {T I : Type*} [TopologicalSpace T] [Fintype I]
    (s : I → Set T) (hs : ∀ i, IsOpen (s i)) (hd : ∀ i, Dense (s i)) :
    Dense (⋂ i, s i) := by
  classical
  have h (f : Finset I) : Dense {z | ∀ i ∈ f, z ∈ s i} := by
    induction f using Finset.induction_on with
    | empty =>
      convert (dense_univ : Dense (Set.univ : Set T)) using 1
      ext z
      simp
    | @insert i f _hi ih =>
      have he : {z | ∀ j ∈ insert i f, z ∈ s j} =
          s i ∩ {z | ∀ j ∈ f, z ∈ s j} := by
        ext z
        simp only [Set.mem_ofPred_eq,Finset.mem_insert,Set.mem_inter_iff]
        constructor
        · intro hz
          exact ⟨hz i (Or.inl rfl),fun j hj => hz j (Or.inr hj)⟩
        · rintro ⟨hz,hf⟩ j (rfl | hj)
          · exact hz
          · exact hf j hj
      rw [he]
      exact (hd i).inter_of_isOpen_left ih (hs i)
  have he : (⋂ i, s i) = {z | ∀ i ∈ (Finset.univ : Finset I), z ∈ s i} := by
    ext z
    simp
  rw [he]
  exact h Finset.univ

theorem actual_ordered_chart_open_dense {k : Type u} [CommRing k]
    {X : Scheme.{u}} [IrreducibleSpace X]
    (p : X ⟶ Spec (CommRingCat.of k)) [Flat p] [LocallyOfFinitePresentation p]
    {n : ℕ} (A : Fin n → CommAlgCat.{u} k)
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ X) [∀ i, IsOpenImmersion (v i)]
    (hn : ∀ i, Nonempty (Spec (CommRingCat.of (A i)))) :
    Dense (orderedChartOpen p A v : Set (orderedPower p n)) := by
  change Dense (((⨅ i : Fin n, orderedProjection p n i ⁻¹ᵁ (v i).opensRange) :
    (orderedPower p n).Opens) : Set (orderedPower p n))
  rw [Opens.coe_iInf]
  apply dense_iInter_finite_of_open
  · intro i
    exact (orderedProjection p n i ⁻¹ᵁ (v i).opensRange).isOpen
  · intro i
    let _ : Nonempty (Spec (CommRingCat.of (A i))) := hn i
    let _ : UniversallyOpen (orderedProjection p n i) :=
      orderedProjection_universallyOpen p n i
    have hd : Dense (Set.range (v i)) :=
      (v i).isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace
    exact hd.preimage (orderedProjection p n i).isOpenMap

/-- A nonzero element in the actual integral parameter ring cuts out a
dense principal open in the genuine chart. Its image remains a dense
open in the original full ordered configuration space. -/
theorem actual_ordered_parameter_rank_open_dense {k : Type u} [CommRing k]
    {X : Scheme.{u}} [IrreducibleSpace X]
    (p : X ⟶ Spec (CommRingCat.of k)) [Flat p] [LocallyOfFinitePresentation p]
    [IsSeparated p]
    {n : ℕ} (A : Fin n → CommAlgCat.{u} k)
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ X) [∀ i, IsOpenImmersion (v i)]
    (hn : ∀ i, Nonempty (Spec (CommRingCat.of (A i))))
    [IsDomain (orderedParameterRing A)] (δ : orderedParameterRing A) (hδ : δ ≠ 0)
    (e : orderedParameterScheme A ≅ (orderedChartOpen p A v).toScheme) :
    let D : (orderedParameterScheme A).Opens := PrimeSpectrum.basicOpen δ
    let j := D.ι ≫ e.hom ≫ (orderedChartOpen p A v).ι
    ∃ G : (orderedPower p n).Opens,
      (G : Set (orderedPower p n)) = Set.range j ∧
      Dense (G : Set (orderedPower p n)) ∧
      Dense ((orderedDistinctOpen p n).ι ⁻¹' (G : Set (orderedPower p n))) := by
  let D : (orderedParameterScheme A).Opens := PrimeSpectrum.basicOpen δ
  let U := orderedChartOpen p A v
  let j : D.toScheme ⟶ orderedPower p n := D.ι ≫ e.hom ≫ U.ι
  have hD : Dense (D : Set (orderedParameterScheme A)) := by
    change Dense (PrimeSpectrum.basicOpen δ : Set (PrimeSpectrum (orderedParameterRing A)))
    apply PrimeSpectrum.isOpen_basicOpen.dense
    refine ⟨⟨⊥,Ideal.isPrime_bot⟩,?_⟩
    exact (PrimeSpectrum.mem_basicOpen δ _).2 (fun h => hδ (Ideal.mem_bot.mp h))
  have hd₁ : DenseRange D.ι := by
    rw [DenseRange, Scheme.Opens.range_ι]
    exact hD
  have hd₂ : DenseRange U.ι := by
    rw [DenseRange, Scheme.Opens.range_ι]
    exact actual_ordered_chart_open_dense p A v hn
  have he : DenseRange e.hom := e.hom.homeomorph.surjective.denseRange
  have hj : DenseRange j := by
    change DenseRange (U.ι ∘ e.hom ∘ D.ι)
    exact hd₂.comp (he.comp hd₁ e.hom.continuous) U.ι.continuous
  let _ : IsOpenImmersion j := by
    dsimp only [j]
    infer_instance
  let G := j.opensRange
  refine ⟨G,rfl,hj,?_⟩
  exact Dense.preimage (show Dense (G : Set (orderedPower p n)) from hj)
    (orderedDistinctOpen p n).ι.isOpenEmbedding.isOpenMap

end
end BiranII.NativeOrderedParameterDensity
