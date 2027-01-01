import BiranIIActualDNCPolynomialChartMap

/-! Recover the coefficients from the products of τ with the original homogeneous ratios. -/
namespace BiranII
open AlgebraicGeometry MvPolynomial
noncomputable section
universe u
variable {R : Type u} [CommRing R] (τ : R)

def firstDNCScaleOriginal : firstDNCPoly R →+* firstDNCPoly R :=
  eval₂Hom C (fun i => C τ * X i)

theorem firstDNCScaleOriginal_C (r : R) : firstDNCScaleOriginal τ (C r) = C r :=
  eval₂Hom_C _ _ r

theorem firstDNCScaleOriginal_X (i : Fin 2) :
    firstDNCScaleOriginal τ (X i) = C τ * X i := eval₂Hom_X' _ _ i

variable [IsDomain R] (hτ : τ ≠ 0)

theorem firstDNCActualPolyToChart_coefficients :
    (firstDNCActualPolyToChart τ hτ).comp (firstDNCScaleOriginal τ) =
      algebraMap (firstDNCPoly R) (firstDNCActualTauChart τ hτ) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    change firstDNCActualPolyToChart τ hτ (firstDNCScaleOriginal τ (C r)) = _
    rw [firstDNCScaleOriginal_C, firstDNCActualPolyToChart_C]
  · intro i
    change firstDNCActualPolyToChart τ hτ (firstDNCScaleOriginal τ (X i)) = _
    rw [firstDNCScaleOriginal_X, firstDNCActualPolyToChart_X_scaled]

theorem firstDNCActualPolyToChart_surjective : Function.Surjective (firstDNCActualPolyToChart τ hτ) := by
  let A := firstDNCPoly R
  let C₀ := firstDNCActualTauChart τ hτ
  let φ := firstDNCActualPolyToChart τ hτ
  let S : Subalgebra A C₀ :=
    { toSubsemiring := φ.range.toSubsemiring
      algebraMap_mem' := fun r => ⟨firstDNCScaleOriginal τ r,
        RingHom.congr_fun (firstDNCActualPolyToChart_coefficients τ hτ) r⟩ }
  have htop : Algebra.adjoin A {firstDNCActualRatio τ hτ 0, firstDNCActualRatio τ hτ 1} = ⊤ :=
    firstReesChart_adjoin_original_ratios (firstDNCOriginalCenter τ) (firstDNCTauIndex τ hτ)
      (firstDNCVarIndex τ 0) (firstDNCVarIndex τ 1) rfl
  have hle : Algebra.adjoin A {firstDNCActualRatio τ hτ 0, firstDNCActualRatio τ hτ 1} ≤ S := by
    apply Algebra.adjoin_le_iff.mpr
    intro z hz
    rcases Set.mem_insert_iff.mp hz with (rfl | h)
    · exact ⟨X 0,firstDNCActualPolyToChart_X τ hτ 0⟩
    · have hh := Set.mem_singleton_iff.mp h
      subst z
      exact ⟨X 1,firstDNCActualPolyToChart_X τ hτ 1⟩
  rw [htop] at hle
  intro z
  have hz : z ∈ S := hle (show z ∈ (⊤ : Subalgebra A C₀) from by simp)
  exact hz

end
end BiranII
