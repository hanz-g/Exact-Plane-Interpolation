import BiranIIProjReadIdeal

/-! Linear comparison, including exponent zero. The base map itself
is the forward map on powers; no dimension count is used. -/
namespace BiranII
noncomputable section
universe u
variable {A R K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [IsDomain A] [Algebra.FiniteType K A]
    [Algebra.IsStandardSmoothOfRelativeDimension 2 K A]
    [CommRing R] [Algebra A R]
    (p : A →ₐ[K] K) (r : ∀ t : projIndex (atPoint p), R →ₐ[A] projChart (atPoint p) t)
    (n : ℕ)

def projReadPowerMap : ↥(atPoint p ^ n) →ₗ[A] ↥((projReadIdeal r n).restrictScalars A) where
  toFun a := ⟨algebraMap A R a.val, by
    change a.val ∈ (projReadIdeal r n).comap (algebraMap A R)
    rw [projRead_contract]
    exact a.property⟩
  map_add' a b := Subtype.ext (map_add (algebraMap A R) a.val b.val)
  map_smul' a b := Subtype.ext ((Algebra.linearMap A R).map_smul a b.val)

def projReadPowerEquiv (hp : hasChartPair (atPoint p))
    (hr : ∃ t, Function.Injective (r t)) :
    ↥(atPoint p ^ n) ≃ₗ[A] ↥((projReadIdeal r n).restrictScalars A) := by
  apply LinearEquiv.ofBijective (projReadPowerMap p r n)
  have h := projRead_bijective r hp hr
  constructor
  · intro a b e
    exact Subtype.ext (h.1 (congrArg Subtype.val e))
  · intro s
    obtain ⟨a, ha⟩ := h.2 s.val
    have he : a ∈ (projReadIdeal r n).comap (algebraMap A R) := by
      change algebraMap A R a ∈ projReadIdeal r n
      rw [ha]
      exact s.property
    rw [projRead_contract] at he
    exact ⟨⟨a, he⟩, Subtype.ext ha⟩

end
end BiranII
