import BiranIIFrame
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Nonvanishing minors from polynomially varying frames. -/
namespace BiranII
open Module Polynomial Filter
noncomputable section
variable {K : Type*} [Field K] {m n : ℕ}

def evaluatedColumn (p : Fin n → K[X]) (t : K) : Fin n → K := fun i => (p i).eval t

def coordinateMinor (P : Fin m → Fin n → K[X]) (e : Fin m → Fin n) :
    Matrix (Fin m) (Fin m) K[X] :=
  Matrix.of fun i j => P j (e i)

theorem minor_at_zero (P : Fin m → Fin n → K[X]) (e : Fin m → Fin n)
    (h : ∀ i j, (P j (e i)).eval 0 = if i = j then 1 else 0) :
    (evalRingHom (0 : K)).mapMatrix (coordinateMinor P e) = 1 := by
  ext i j
  rw [Matrix.one_apply]
  exact h i j

theorem eventually_minor (P : Fin m → Fin n → K[X]) (e : Fin m → Fin n)
    (h : ∀ i j, (P j (e i)).eval 0 = if i = j then 1 else 0) :
    ∀ᶠ t : K in cofinite, LinearIndependent K (fun j => evaluatedColumn (P j) t) := by
  have hn : (coordinateMinor P e).det ≠ 0 := by
    intro he
    have hu := (evalRingHom (0 : K)).map_det (coordinateMinor P e)
    rw [he, map_zero, minor_at_zero P e h, Matrix.det_one] at hu
    exact zero_ne_one hu
  refine (eventually_cofinite_not_isRoot hn).mono ?_
  intro t ht
  have ha : ((evalRingHom t).mapMatrix (coordinateMinor P e)).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact ht
  let ρ : (Fin n → K) →ₗ[K] (Fin m → K) :=
    { toFun := fun v i => v (e i), map_add' := by intros; rfl, map_smul' := by intros; rfl }
  apply LinearIndependent.of_comp ρ
  exact Matrix.linearIndependent_cols_of_det_ne_zero ha

theorem frame_rank (U : Submodule K (Fin n → K)) {v : Fin m → Fin n → K}
    (hv : LinearIndependent K v) (h : ∀ j, v j ∈ U) : m ≤ finrank K U := by
  let w : Fin m → U := fun j => ⟨v j,h j⟩
  have hw : LinearIndependent K w := LinearIndependent.of_comp U.subtype hv
  simpa only [Fintype.card_fin] using hw.fintype_card_le_finrank

def edgeRows (l : ℕ) (hm : m ≤ n) (i : Fin m) : Fin n :=
  ⟨if i.val < l then i.val else n - m + i.val, by split <;> omega⟩

theorem edge_injective (l : ℕ) (hm : m ≤ n) : Function.Injective (edgeRows l hm) := by
  intro i j he
  have eq := congrArg Fin.val he
  simp only [edgeRows] at eq
  apply Fin.ext
  split_ifs at eq <;> omega

theorem edge_cover {l r : ℕ} (hm : m ≤ n) (h : m ≤ l + r) (i : Fin m) :
    (edgeRows l hm i).val < l ∨ (edgeRows l hm i).rev.val < r := by
  change (edgeRows l hm i).val < l ∨ n - ((edgeRows l hm i).val + 1) < r
  simp only [edgeRows]
  split <;> omega

end
end BiranII
