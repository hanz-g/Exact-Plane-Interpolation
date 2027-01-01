import BiranIIReesLocalization

/-! The chart cut out in A_f by the Rees fractions is A-isomorphic to
the one in the function field. The inverse uses the actual inverse of f
in the localization, not an extra surjectivity hypothesis. -/
namespace BiranII
noncomputable section
variable {A : Type*} [CommRing A] (S L : Type*) [CommRing S] [Field L]
  [Algebra A S] [Algebra A L] [IsFractionRing A L] {f : A}
  [IsLocalization.Away f S] (hf : f ≠ 0) (I : Ideal A)

def localizedChart : Subalgebra A S :=
  (reesChart I f L).comap (chartFraction S L hf)

theorem localized_chart_mem (hi : f ∈ I) (z : S) :
    z ∈ localizedChart S L hf I ↔
      ∃ k : ℕ, ∃ a ∈ I ^ k, algebraMap A S f ^ k * z = algebraMap A S a :=
  chart_fraction_mem S L hf I hi z

def localizedChartMap : localizedChart S L hf I →ₐ[A] reesChart I f L :=
  ((chartFraction S L hf).comp (localizedChart S L hf I).val).codRestrict _
    fun x => x.property

theorem localized_chart_bijective (hi : f ∈ I) :
    Function.Bijective (localizedChartMap S L hf I) := by
  constructor
  · intro x y h
    exact Subtype.ext (chart_fraction_injective S L hf (congrArg Subtype.val h))
  · intro z
    obtain ⟨k,a,ha,e⟩ := chart_fraction I f hi hf z.property
    let w := (IsLocalization.Away.invSelf f : S)^k * algebraMap A S a
    have hw : algebraMap A S f ^ k * w = algebraMap A S a := by
      dsimp only [w]
      rw [← mul_assoc, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, one_mul]
    have hw' := congrArg (chartFraction S L hf) hw
    rw [map_mul,map_pow,AlgHom.commutes,AlgHom.commutes,mul_comm] at hw'
    refine ⟨⟨w,(localized_chart_mem S L hf I hi w).mpr ⟨k,a,ha,hw⟩⟩,Subtype.ext ?_⟩
    have nz : algebraMap A L f ≠ 0 := fun h => hf (IsFractionRing.to_map_eq_zero_iff.mp h)
    exact mul_right_cancel₀ (pow_ne_zero k nz) (hw'.trans e.symm)

def localizedChartEquiv (hi : f ∈ I) :
    localizedChart S L hf I ≃ₐ[A] reesChart I f L :=
  AlgEquiv.ofBijective _ (localized_chart_bijective S L hf I hi)

end
end BiranII
