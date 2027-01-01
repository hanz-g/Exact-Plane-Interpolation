import BiranIILine

/-! An ordinary jet separates or surjects at every length. This treats prescribed spaces of every dimension in one calculation. -/
namespace EPI.MovingZero
noncomputable section
set_option autoImplicit false
open Filter Module LinearMap
variable {K : Type*} [Field K] {X : Type*}
  {V : Type*} [AddCommGroup V] [Module K V]
  {W : Type*} [AddCommGroup W] [Module K W]


open BiranII
variable {H : Type*} [AddCommGroup H] [Module K H]
  {J : Type*} [AddCommGroup J] [Module K J] {k e a : ℕ}

def readTo (f : ℕ → V →ₗ[K] K) (n : ℕ) : V →ₗ[K] (Fin n → K) :=
  LinearMap.pi fun i => f i.val

def Separate (f : ℕ → V →ₗ[K] K) : Prop :=
  ∀ v, (∀ j < finrank K V, f j v = 0) → v = 0

variable {f : ℕ → V →ₗ[K] K}

theorem Separate.inj (hf : Separate f) (h : finrank K V ≤ k) :
    Function.Injective (readTo f k) := by
  rw [← ker_eq_bot,ker_eq_bot']
  intro x hx
  exact hf x fun j hj => congrFun hx ⟨j,hj.trans_le h⟩

theorem Separate.surj [FiniteDimensional K V] (hf : Separate f) (h : k ≤ finrank K V) :
    Function.Surjective (readTo f k) := by
  have q := hf.inj (k:=finrank K V) le_rfl
  have g := (injective_iff_surjective_of_finrank_eq_finrank (by simp)).mp q
  intro v
  obtain ⟨x,e⟩ := g (fun j => if b : j.val < k then v ⟨j.val,b⟩ else 0)
  refine ⟨x,?_⟩
  funext i
  have z := congrFun e ⟨i.val,i.isLt.trans_le h⟩
  rw [dite_eq_left i.isLt] at z
  exact z

theorem Separate.rank [FiniteDimensional K V] (hf : Separate f) (k : ℕ) :
    finrank K (range (readTo f k)) = min (finrank K V) k := by
  rcases le_total (finrank K V) k with a|a
  · rw [min_eq_left a,finrank_range_of_inj (hf.inj a)]
  rw [min_eq_right a,range_eq_top.mpr (hf.surj a),finrank_top]
  simp

end
end EPI.MovingZero
