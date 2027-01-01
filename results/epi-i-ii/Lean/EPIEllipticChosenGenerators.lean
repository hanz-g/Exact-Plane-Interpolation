import EPIEllipticAllRectangles

/-! A separated family over K needs lifts of the original generators only, over any common overfield. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open PowerSeries Module LinearMap
open scoped TensorProduct Classical
variable {K : Type*} [Field K] {S : Type*} [Field S] [Algebra K S]
    {V : Type*} [AddCommGroup V] [Module K V] {n : ℕ}

def overRows (S : Type*) [Field S] [Algebra K S] (x : Rows K n) : Rows S n :=
  fun i => PowerSeries.map (algebraMap K S) (x i)

theorem overRows_flat (S : Type*) [Field S] [Algebra K S] {x : Rows K n}
    {m : ℕ → ℤ} (a : FlatJet n m (fromTop x)) :
    FlatJet n m (fromTop (overRows S x)) := by
  intro i h j t
  unfold fromTop overRows
  rw [coeff_map]
  exact (congrArg (algebraMap K S) (a i h j t)).trans (map_zero _)

theorem finite_lifts [FiniteDimensional K V] (F : V →ₗ[K] Rows K n)
    {T : Type*} [AddCommGroup T] [Module S T]
    (M : Rows S n →ₗ[S] T) (h : Function.Injective (M.comp (extendRows S F)))
    {U : Type*} [AddCommGroup U] [Module S U] [FiniteDimensional S U]
    (L : U →ₗ[S] T) (e : ∀ x : V, ∃ y : U, L y = M (overRows S (F x))) :
    finrank K V ≤ finrank S U := by
  let b := finBasis K V
  let Z := M.comp (extendRows S F)
  choose y f using fun i => e (b i)
  have eq : L ∘ y = Z ∘ (b.baseChange S) := by
    funext i
    have q : extendRows S F ((b.baseChange S) i) = overRows S (F (b i)) := by
      funext j
      rw [Basis.baseChange_apply,extendRows_tmul,one_smul]
      rfl
    unfold Z
    rw [Function.comp_apply,f,Function.comp_apply,LinearMap.comp_apply,q]
  have r : LinearIndependent S y := by
    apply LinearIndependent.of_comp L
    rw [eq]
    exact (b.baseChange S).linearIndependent.map' Z (LinearMap.ker_eq_bot.mpr h)
  simpa using r.fintype_card_le_finrank

end
end EPI.Elliptic
