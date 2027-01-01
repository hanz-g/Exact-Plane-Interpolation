import BiranIIFormalRows

/-! The change between scaled component rows and the formal Hasse
    matrix consists of invertible row operations over the generic field. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {K V W ι : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [FiniteDimensional K V] [Fintype ι] (L : Type*) [Field L] [Algebra (PowerSeries K) L]

theorem change_row_basis (E : ℕ → V →ₗ[K] W) (g : W ≃ₗ[K] W) (u : Fin (finrank K V) → L) :
    genericMap L (fun i => g.toLinearMap.comp (E i)) u = 0 ↔ genericMap L E u = 0 := by
  constructor
  · intro h
    funext c
    have e : (c.comp g.symm.toLinearMap).comp g.toLinearMap = c :=
      LinearMap.ext fun x => congrArg c (g.symm_apply_apply x)
    have d : genericMap L E u ((c.comp g.symm.toLinearMap).comp g.toLinearMap) = 0 :=
      congrFun h (c.comp g.symm.toLinearMap)
    rwa [e] at d
  · intro h
    funext c
    exact congrFun h (c.comp g.toLinearMap)

theorem site_rows (n : ι → ℕ) (E : ℕ → V →ₗ[K] Targets K n)
    (u : Fin (finrank K V) → L) :
    genericMap L E u = 0 ↔
      ∀ i, ∀ s : Fin (n i), genericMap L (fun j => (jetPart n i s).comp (E j)) u = 0 := by
  rw [rows_family_iff]
  exact forall_congr' fun i => rows_family_iff L (fun j => (proj i : Targets K n →ₗ[K] Lower K (n i)).comp (E j)) u

variable [IsFractionRing (PowerSeries K) L] [Infinite K]
  (F : ∀ j, V →ₗ[K] Layer K j) (n : ι → ℕ) (p : ι → K × K)

theorem moving_kernel (a b t : K) (ht : t ≠ 0) :
    ker (genericMap L (tangentFamily F (layerAt n p) a b t ht)) =
    ker (genericMap L (movingJet F n ((pointMotion a b t ht).symm ∘ p))) := by
  ext u
  rw [mem_ker,mem_ker,site_rows,site_rows]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro s
  rw [drop_shift L _ s.val (tangent_early F n p a b t ht i s)]
  simp only [tangent_late]
  exact change_row_basis L _ _ _

end
end BiranII
