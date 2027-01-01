import BiranIIRowShift
import BiranIIRestriction

/-! The first obstruction map for a formal family of matrices. No
    assumption that the right-hand space is finite dimensional. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {K V W U S : Type*} [Field K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [AddCommGroup S] [Module K S]
  [AddCommGroup U] [Module K U]
  (L : Type*) [Field L] [Algebra (PowerSeries K) L]
  (E : ℕ → V →ₗ[K] W)

theorem detected_product {A : V →ₗ[K] S} {B : V →ₗ[K] U}
    (ha : detected L E A) (hb : detected L E B) :
    detected L E (A.prod B) := by
  intro c
  obtain ⟨g,z,hg,hz⟩ := ha (c.comp (inl K S U))
  obtain ⟨f,y,hf,hy⟩ := hb (c.comp (inr K S U))
  refine ⟨g+f,fun v => z v + y v,?_,?_⟩
  · intro v
    rw [LinearMap.add_apply,hg,hf,map_add]
  · intro v
    rw [map_add,hz,hy,comp_apply,comp_apply,← map_add]
    simp [Prod.mk_add_mk]

def firstRow : V →ₗ[K] (W ⧸ range (E 0)) :=
  (range (E 0)).mkQ.comp (E 1)

def firstRank : ℕ := finrank K ((ker (E 0)).map (firstRow E))

variable [IsFractionRing (PowerSeries K) L]

theorem first_obstruction :
    finrank L (ker (genericMap L E)) + firstRank E ≤ finrank K (ker (E 0)) := by
  have ha : detected L E (E 0) := by
    simpa using detects_row (j := 0) L E (LinearMap.id : W →ₗ[K] W)
      (fun i hi => (Nat.not_lt_zero i hi).elim)
  have hb : detected L E (firstRow E) := by
    refine detects_row (j := 1) L E (range (E 0)).mkQ ?_
    intro i hi x
    have : i = 0 := by omega
    subst i
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact mem_range_self _ _
  have h := detected_bound L E _ (detected_product L E ha hb)
  rw [ker_prod] at h
  unfold firstRank
  have b := image_kernel (firstRow E) (ker (E 0))
  omega
end
end BiranII
