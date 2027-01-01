import BiranIISeries

/-! Rows of a formal matrix that admit a regular normalization. A detected
    equation need not represent an individual original row. Arbitrary
    combinations over the fraction field are allowed if all columns of
    the combination are regular. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {K V W S : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup S] [Module K S]
  [FiniteDimensional K V] (L : Type*) [Field L] [Algebra (PowerSeries K) L]

def detected (E : ℕ → V →ₗ[K] W) (A : V →ₗ[K] S) : Prop :=
  ∀ c : S →ₗ[K] K, ∃ l : ((W →ₗ[K] K) → L) →ₗ[L] L, ∃ z : V → PowerSeries K,
    (∀ x, l (genericMap L E (liftVector L K x)) = algebraMap (PowerSeries K) L (z x)) ∧
    ∀ x, PowerSeries.constantCoeff (z x) = c (A x)

variable [IsFractionRing (PowerSeries K) L]

theorem detected_minor (E : ℕ → V →ₗ[K] W) (A : V →ₗ[K] S) (h : detected L E A)
    {m : ℕ} (x : Fin m → V) (c : Fin m → S →ₗ[K] K)
    (h0 : ∀ i j, c i (A (x j)) = if i = j then 1 else 0) :
    m ≤ finrank L (range (genericMap L E)) := by
  choose l z hl hz using fun i => h (c i)
  let M : Matrix (Fin m) (Fin m) (PowerSeries K) := Matrix.of (fun i j => z i (x j))
  have hu : PowerSeries.constantCoeff.mapMatrix M = 1 := by
    ext i j
    rw [Matrix.one_apply]
    exact (hz i (x j)).trans (h0 i j)
  have hM : M.det ≠ 0 := by
    intro he
    have hm := PowerSeries.constantCoeff.map_det M
    rw [he,map_zero,hu,Matrix.det_one] at hm
    exact zero_ne_one hm
  have hdet : ((algebraMap (PowerSeries K) L).mapMatrix M).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact fun hh => hM (IsFractionRing.to_map_eq_zero_iff.mp hh)
  let w : Fin m → range (genericMap L E) := fun j =>
    ⟨genericMap L E (liftVector L K (x j)),mem_range_self _ _⟩
  let e := (LinearMap.pi l).comp (range (genericMap L E)).subtype
  have eq : e ∘ w = ((algebraMap (PowerSeries K) L).mapMatrix M).col := by
    funext j i
    exact hl i (x j)
  have hw : LinearIndependent L w := by
    apply LinearIndependent.of_comp e
    rw [eq]
    exact Matrix.linearIndependent_cols_of_det_ne_zero hdet
  simpa only [Fintype.card_fin] using hw.fintype_card_le_finrank

theorem detected_bound (E : ℕ → V →ₗ[K] W) (A : V →ₗ[K] S) (h : detected L E A) :
    finrank L (ker (genericMap L E)) ≤ finrank K (ker A) := by
  let R := range A
  let b := finBasis K R
  obtain ⟨l,hl⟩ := R.subtype.exists_leftInverse_of_injective R.ker_subtype
  choose x hx using (fun j => (b j).property : ∀ j, ∃ v, A v = (b j).val)
  have h0 : ∀ i j, ((b.coord i).comp l) (A (x j)) = if i = j then 1 else 0 := by
    intro i j
    have e : l (b j).val = b j := LinearMap.congr_fun hl (b j)
    rw [hx,comp_apply,e,b.coord_apply,b.repr_self_apply]
    simp [eq_comm]
  have ht : finrank K (range A) ≤ finrank L (range (genericMap L E)) :=
    detected_minor L E A h x _ h0
  have a := (genericMap L E).finrank_range_add_finrank_ker
  rw [finrank_pi,Fintype.card_fin] at a
  have b0 := A.finrank_range_add_finrank_ker
  omega

end
end BiranII
