import BiranIINativeOriginalMovingDirectionNativeRoster

/-! Exact terminal rank comparison for the arbitrary native coefficient
roster. Elaborate the finite matrix-family proposition once, before
inserting the large dependent native chart carrier. Replace the entire
family by the previously checked identical common-degree matrix. -/
namespace BiranII.NativeOriginalMovingDirectionNativeRosterRank
open EPIOneMarkedRees EPI.Incidence.Coble.PlaneBlowup
open BiranII.NativeOriginalMovingDirectionRankOpen
open BiranII.NativeOriginalMovingDirectionNativeRoster
open Module LinearMap
open scoped Matrix
set_option autoImplicit false
noncomputable section
universe u w
variable {k : Type u} [Field k]
variable {J : Type w} [Fintype J]

def DirectionMatrixConvexData
    (M : (m : ℕ) → Matrix (DirectionRowIndex m) J (Polynomial k)) (n : ℕ) : Prop :=
  ∃ d : Polynomial k, d ≠ 0 ∧ (∃ t : k, d.eval t ≠ 0) ∧
    ∀ t : k, d.eval t ≠ 0 →
    2 * Module.finrank k (ker ((M (n+1)).map (Polynomial.evalRingHom t)).mulVecLin) ≤
      Module.finrank k (ker ((M n).map (Polynomial.evalRingHom t)).mulVecLin) +
      Module.finrank k (ker ((M (n+2)).map (Polynomial.evalRingHom t)).mulVecLin) + 1

theorem actual_native_chart_moving_direction_pointwise_discrete_convex
    [CharZero k] (p : k × k) (i : Fin 2) (n : ℕ) (y : J → NativeChart p i) :
    DirectionMatrixConvexData (fun m => nativeChartMovingDirectionMatrix p i m y) n := by
  obtain ⟨ℓ,f,hOrder,hy⟩ := actual_native_direction_chart_roster_common_numerator p i y
  have hM : (fun m => nativeChartMovingDirectionMatrix p i m y) =
      (fun m => nativeMovingDirectionMatrix p i ℓ m f) :=
    funext fun m => nativeChartMovingDirectionMatrix_eq p i ℓ m f y (fun j => (hy j).2)
  rw [hM]
  exact actual_native_moving_direction_pointwise_discrete_convex p i ℓ n f hOrder

end
end BiranII.NativeOriginalMovingDirectionNativeRosterRank
