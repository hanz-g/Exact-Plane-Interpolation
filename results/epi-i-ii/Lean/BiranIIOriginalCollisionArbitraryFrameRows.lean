import BiranIIColumnValue
import BiranIIIdentify

/-! At each distinct collision centre the chosen general GL₂ frame
need not lie in the special three-parameter family. Its literal
binary-column action is an equivalence, and the normalized tangent
rows have the same generic kernel as the original Hasse evaluation at
the inverse moving marked points. The degree-dependent row scaling is
removed only over the fraction field. -/
namespace BiranII.OriginalCollisionArbitraryFrameRows
open Module LinearMap
set_option autoImplicit false
noncomputable section

def collisionBinaryFrame
    {k : Type*} [Field k] [Infinite k]
    (g : (k × k) ≃ₗ[k] (k × k)) (j : ℕ) : Layer k j ≃ₗ[k] Layer k j := by
  have hs : Function.Surjective (changeColumns (g (0,1)) (g (1,0))) := by
    have h : changeColumns (g (0,1)) (g (1,0)) = g.toLinearMap :=
      recover_columns g.toLinearMap
    rw [h]
    exact g.surjective
  have hi := binary_column_injective hs j
  exact LinearEquiv.ofBijective (binaryColumns (g (0,1)) (g (1,0)) j)
    ⟨hi,LinearMap.surjective_of_injective hi⟩

theorem collisionBinaryFrame_toLinearMap
    {k : Type*} [Field k] [Infinite k]
    (g : (k × k) ≃ₗ[k] (k × k)) (j : ℕ) :
    (collisionBinaryFrame g j).toLinearMap = binaryColumns (g (0,1)) (g (1,0)) j := rfl

theorem collisionBinaryFrame_represents
    {k : Type*} [Field k] [Infinite k]
    (g : (k × k) ≃ₗ[k] (k × k)) (j : ℕ) :
    represents (collisionBinaryFrame g j) g := by
  intro c z
  change homValue (binaryColumns (g (0,1)) (g (1,0)) j c) z = homValue c (g z)
  rw [column_value]
  exact congrArg (homValue c) (DFunLike.congr_fun (recover_columns g.toLinearMap) z)

theorem actual_original_arbitrary_frame_moving_kernel
    {k V I : Type*} [Field k] [Infinite k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [Fintype I]
    (L : Type*) [Field L] [Algebra (PowerSeries k) L] [IsFractionRing (PowerSeries k) L]
    (F : ∀ j, V →ₗ[k] Layer k j) (n : I → ℕ) (p : I → k × k)
    (g : (k × k) ≃ₗ[k] (k × k)) :
    ker (genericMap L (turnSeries F (layerAt n p) (collisionBinaryFrame g))) =
      ker (genericMap L (movingJet F n (g.symm ∘ p))) := by
  let b := collisionBinaryFrame g
  ext u
  rw [mem_ker,mem_ker,site_rows,site_rows]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro s
  have hEarly (j : ℕ) (hj : j < s.val) (x : V) :
      (jetPart n i s).comp (turnSeries F (layerAt n p) b j) x = 0 :=
    high_jet (p i) hj ((b j).symm (F j x))
  rw [drop_shift L _ s.val hEarly]
  have hLate (r : ℕ) :
      (jetPart n i s).comp (turnSeries F (layerAt n p) b (r+s.val)) =
        (b s.val).symm.toLinearMap.comp
          ((jetPart n i s).comp (movingJet F n (g.symm ∘ p) r)) := by
    apply LinearMap.ext
    intro x
    exact hasse_transport (represents_symm (collisionBinaryFrame_represents g (r+s.val)))
      (represents_symm (collisionBinaryFrame_represents g s.val)) (p i) (F (r+s.val) x)
  simp only [hLate]
  exact change_row_basis L _ _ _

end
end BiranII.OriginalCollisionArbitraryFrameRows
