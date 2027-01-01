import BiranIIFixedTwistNormalized
import BiranIIIdentify

/-! On the generic fibre the scaled rows agree with actual Hasse jets
on linearly moved points. Use one linear change for every degree. -/
namespace BiranII.FixedTwist
open Module LinearMap
set_option autoImplicit false
noncomputable section
variable {K V ι : Type*} [Field K] [Infinite K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Fintype ι] (L : Type*) [Field L]
  [Algebra (PowerSeries K) L] [IsFractionRing (PowerSeries K) L]
  (F : ∀ j, V →ₗ[K] Layer K j) (n : ι → ℕ) (p : ι → K × K)
  (g : ∀ j, Layer K j ≃ₗ[K] Layer K j) (G : (K × K) ≃ₗ[K] (K × K))

theorem moved_kernel (hg : ∀ j, represents (g j).symm G) :
    ker (genericMap L (turnSeries F (layerAt n p) g)) =
    ker (genericMap L (movingJet F n (G ∘ p))) := by
  let E := turnSeries F (layerAt n p) g
  have he (i : ι) (s : Fin (n i)) (j : ℕ) (hj : j < s.val) (v : V) :
      jetPart n i s (E j v) = 0 :=
    high_jet (p i) hj ((g j).symm (F j v))
  have hl (i : ι) (s : Fin (n i)) (r : ℕ) :
      (jetPart n i s).comp (E (r+s.val)) = (g s.val).symm.toLinearMap.comp
        ((jetPart n i s).comp (movingJet F n (G ∘ p) r)) :=
    LinearMap.ext fun v => hasse_transport (hg _) (hg _) (p i) (F _ v)
  ext x
  change x ∈ ker (genericMap L E) ↔ _
  rw [mem_ker,mem_ker,site_rows,site_rows]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro s
  rw [drop_shift L _ s.val (he i s)]
  simp only [hl]
  exact change_row_basis L _ _ _

end
end BiranII.FixedTwist
