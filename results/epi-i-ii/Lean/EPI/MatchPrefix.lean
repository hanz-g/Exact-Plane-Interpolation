import EPI.MatchSpaces
import BiranIILine

/-! General initial jets on an arbitrary subspace, including truncation
beyond its dimension. Rows are Taylor coefficients in the affine chart. -/
namespace EPI.Matching
open Finset Module LinearMap
noncomputable section
set_option autoImplicit false

variable {I : Type*} [DecidableEq I]

open BiranII Filter
variable {K : Type*} [Field K] {n a : ℕ}

def takeRows (h : a ≤ n) : (Fin n → K) →ₗ[K] (Fin a → K) where
  toFun f i := f (i.castLE h)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restricted_rows (U : Submodule K (Fin n → K)) (h : a ≤ n) (u : ordinaryZero U) :
    finrank K (U.map (takeRows h)) = min a (finrank K U) := by
  rcases le_total (finrank K U) a with t|t
  · have g : Set.InjOn (takeRows (K:=K) h) (U : Set (Fin n → K)) := by
      intro x hx y hy e
      apply sub_eq_zero.mp
      apply u _ (U.sub_mem hx hy)
      intro i l
      exact sub_eq_zero.mpr (congrFun e (⟨i.val,l.trans_le t⟩ : Fin a))
    rw [min_eq_right t]
    have inj : Function.Injective ((takeRows h).comp U.subtype) :=
      fun x y he => Subtype.ext (g x.property y.property he)
    have eq := (LinearEquiv.ofInjective _ inj).finrank_eq
    rw [range_comp,Submodule.range_subtype] at eq
    exact eq.symm
  have g : U.map (takeRows h) = ⊤ := by
    refine eq_top_iff.mpr fun y _ => ?_
    let z := fun j : Fin (finrank K U) => if k : j.val < a then y ⟨j.val,k⟩ else 0
    obtain ⟨x,b⟩ := (initial_bijective U u).2 z
    refine ⟨x.val,x.property,?_⟩
    funext i
    have e := congrFun b (i.castLE t)
    change (x.val (i.castLE h)) = (if k : i.val < a then y ⟨i.val,k⟩ else 0) at e
    exact e.trans (dite_eq_left i.isLt)
  rw [g,finrank_top,min_eq_left t]
  simp

theorem shifted_rows [CharZero K] (U : Submodule K (Fin n → K)) (h : a ≤ n) :
    ∀ᶠ t in cofinite, finrank K ((U.map (shift t n).toLinearMap).map (takeRows h)) =
      min a (finrank K U) := by
  filter_upwards [ordinary_shifts U] with t ht
  rw [restricted_rows _ h ht,LinearEquiv.finrank_map_eq]

end
end EPI.Matching
