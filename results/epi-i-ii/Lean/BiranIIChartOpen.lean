import BiranIICharts

/-! Opening an arbitrary formal rank certificate on a reduced affine
    chart presented by its ring of regular functions. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {R K V W P : Type*} [CommRing R] [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W]
  (ev : P → R →+* K) (D : P → V →ₗ[K] W)

def principalOn (ev : P → R →+* K) (test : P → Prop) : Prop :=
  ∃ a : R, (∃ p, ev p a ≠ 0) ∧ ∀ p, ev p a ≠ 0 → test p

theorem arc_locus (L : Type*) [Field L] [Algebra (PowerSeries K) L]
    (E : ℕ → V →ₗ[K] W) (M : Fin (finrank K W) → Fin (finrank K V) → R)
    (hd : ∀ p i j, ev p (M i j) = (finBasis K W).coord i (D p (finBasis K V j)))
    (arc : R →+* L) (dense : ∀ a, (∀ p, ev p a = 0) → arc a = 0)
    (he : ∀ i j, arc (M i j) =
      algebraMap (PowerSeries K) L (rowSeries E (finBasis K V j) ((finBasis K W).coord i))) :
    ∀ b : R, arc b ≠ 0 →
      principalOn ev (fun p => ev p b ≠ 0 ∧ finrank K (ker (D p)) ≤ finrank L (ker (genericMap L E))) := by
  intro b hb
  obtain ⟨a,ha,h⟩ := principal_nullity K M arc
  refine ⟨a*b,?_,?_⟩
  · by_contra! e
    have h := dense (a*b) e
    rw [map_mul] at h
    exact mul_ne_zero ha hb h
  · intro p hp
    rw [map_mul] at hp
    refine ⟨right_ne_zero_of_mul hp,?_⟩
    specialize h (ev p) (left_ne_zero_of_mul hp)
    rwa [specialize_basis (D p) M _ (hd p),specialize_arc L E M arc he] at h

end
end BiranII
