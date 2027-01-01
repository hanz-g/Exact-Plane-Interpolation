import BiranIIActualDNCMarkedTauChartKernel

/-! Conditional recognition in the original first Rees τ chart. The R-algebra
pullback is a supplied chart map; neither existence of the geometric marked
section nor its landing in this open is a conclusion. -/
namespace BiranII
open AlgebraicGeometry MvPolynomial
noncomputable section
universe u

variable {R : Type u} [CommRing R] [IsDomain R] (τ : R) (hτ : τ ≠ 0)

local instance landedPullbackBaseAlgebra : Algebra R (firstDNCActualTauChart τ hτ) :=
  firstDNCActualTauChartBaseAlgebra τ hτ

variable (σs : firstDNCActualTauChart τ hτ →ₐ[R] R) (q : Fin 2 → R)

omit [IsDomain R] in
private theorem landedPullback_coeff (r : R) :
    σs (algebraMap (firstDNCPoly R) (firstDNCActualTauChart τ hτ) (C r)) = r := by
  have hr := σs.commutes r
  change σs (algebraMap (firstDNCPoly R) (firstDNCActualTauChart τ hτ) (C r)) = r at hr
  exact hr

theorem firstDNCLandedPullback_ratio
    (hbase : ∀ i : Fin 2, σs (algebraMap (firstDNCPoly R)
      (firstDNCActualTauChart τ hτ) (X i)) = τ * q i) (i : Fin 2) :
    σs (firstDNCActualRatio τ hτ i) = q i := by
  let κ := algebraMap (firstDNCPoly R) (firstDNCActualTauChart τ hτ)
  have hclear : κ (C τ) * firstDNCActualRatio τ hτ i = κ (X i) := by
    calc
      κ (C τ) * firstDNCActualRatio τ hτ i =
          firstDNCActualPolyToChart τ hτ (C τ * X i) := by
        rw [map_mul, firstDNCActualPolyToChart_C, firstDNCActualPolyToChart_X]
      _ = κ (X i) := firstDNCActualPolyToChart_X_scaled τ hτ i
  apply mul_left_cancel₀ hτ
  calc
    τ * σs (firstDNCActualRatio τ hτ i) =
        σs (κ (C τ)) * σs (firstDNCActualRatio τ hτ i) :=
      congrArg (fun x => x * σs (firstDNCActualRatio τ hτ i))
        (landedPullback_coeff τ hτ σs τ).symm
    _ = σs (κ (C τ) * firstDNCActualRatio τ hτ i) := (map_mul σs _ _).symm
    _ = σs (κ (X i)) := congrArg σs hclear
    _ = τ * q i := hbase i

theorem firstDNCLandedPullback_eq_markedEval
    (hbase : ∀ i : Fin 2, σs (algebraMap (firstDNCPoly R)
      (firstDNCActualTauChart τ hτ) (X i)) = τ * q i) :
    σs.toRingHom = firstDNCMarkedTauChartEval τ hτ q := by
  have hp : σs.toRingHom.comp (firstDNCActualPolyToChart τ hτ) =
      (firstDNCMarkedTauChartEval τ hτ q).comp (firstDNCActualPolyToChart τ hτ) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change σs (firstDNCActualPolyToChart τ hτ (C r)) =
        firstDNCMarkedTauChartEval τ hτ q (firstDNCActualPolyToChart τ hτ (C r))
      rw [firstDNCActualPolyToChart_C, landedPullback_coeff, firstDNCMarkedTauChartEval_coeff]
    · intro i
      change σs (firstDNCActualPolyToChart τ hτ (X i)) =
        firstDNCMarkedTauChartEval τ hτ q (firstDNCActualPolyToChart τ hτ (X i))
      rw [firstDNCActualPolyToChart_X, firstDNCLandedPullback_ratio τ hτ σs q hbase,
        firstDNCMarkedTauChartEval_ratio]
  apply RingHom.ext
  intro t
  obtain ⟨p, rfl⟩ := firstDNCActualPolyToChart_surjective τ hτ t
  exact RingHom.congr_fun hp p

theorem firstDNCLandedPullback_kernel_pair
    (hbase : ∀ i : Fin 2, σs (algebraMap (firstDNCPoly R)
      (firstDNCActualTauChart τ hτ) (X i)) = τ * q i) :
    RingHom.ker σs.toRingHom =
      Ideal.span {firstDNCActualRatio τ hτ 0 -
          algebraMap (firstDNCPoly R) (firstDNCActualTauChart τ hτ) (C (q 0)),
        firstDNCActualRatio τ hτ 1 -
          algebraMap (firstDNCPoly R) (firstDNCActualTauChart τ hτ) (C (q 1))} := by
  rw [firstDNCLandedPullback_eq_markedEval τ hτ σs q hbase]
  exact firstDNCMarkedTauChartEval_kernel_pair τ hτ q

end
end BiranII
