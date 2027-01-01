import BiranIICechModified

/-! Pairwise agreement of local coefficients on every affine
    exceptional chart. The index set may be infinite. -/
namespace BiranII
noncomputable section
variable {K A L ι ρ : Type*} [Field K] [CommRing A] [Algebra K A]
  [Field L] [Algebra K L] [Algebra A L] [IsScalarTower K A L] [IsFractionRing A L]
  (B : ρ → Type*) [∀ j, CommRing (B j)] [∀ j, Algebra K (B j)] [∀ j, Algebra (B j) L]
  [∀ j, IsScalarTower K (B j) L] [∀ j, IsFractionRing (B j) L]
  (v : ρ → L) (hv : ∀ j, v j ≠ 0) (n : ι → ℕ) (x : ι → A →ₐ[K] K)

abbrev blowupLabel (L : Type*) [Field L] [Algebra A L] [∀ j, Algebra (B j) L] :=
  exceptionalLabel x ⊕ (Σ j, modifiedLabel (fun z : occurrences x (B j) L => z.val.2))

def blowupCover : blowupLabel B x L → CoefficientChart K L :=
  Sum.elim (exceptionalCoefficient x n 1 one_ne_zero)
    (fun t => modifiedChart (fun z : occurrences x (B t.1) L => z.val.2)
      (fun z => n z.val.1) (v t.1) (hv t.1) t.2)

theorem blowup_legs :
    legSections (blowupCover B v hv n x) = atlasSections B v n x := by
  ext z
  rw [mem_legs,mem_atlas]
  have h : z ∈ legSections (exceptionalCoefficient x n (1 : L) one_ne_zero) ↔
      ∀ i, exceptionalOrder (atPoint (x i)) (n i) z := by
    rw [exceptional_legs,mul_one]
  rw [mem_legs] at h
  rw [← h]
  constructor
  · intro hz
    refine ⟨fun i => hz (.inl i),fun j => ?_⟩
    rw [secondary,← modified_legs _ _ _ (hv j),mem_legs]
    exact fun t => hz (.inr ⟨j,t⟩)
  rintro ⟨h0,h1⟩ (i|⟨j,t⟩)
  · exact h0 i
  specialize h1 j
  rw [secondary,← modified_legs _ _ _ (hv j),mem_legs] at h1
  exact h1 t

end
end BiranII
