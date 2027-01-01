import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.Filter.Finite

/-! Ordinary jets on a line in characteristic zero. Instead of expanding a
Wronskian, reduce dimension by g ↦ g' f − g f' for one nonzero f in V. -/
namespace BiranII
open Module LinearMap Polynomial Filter
noncomputable section
variable {K : Type*} [Field K]

def bracket (f : K[X]) : K[X] →ₗ[K] K[X] :=
  (LinearMap.mulRight K f).comp derivative - LinearMap.mulRight K (derivative f)

theorem bracket_apply (f g : K[X]) :
    bracket f g = derivative g * f - g * derivative f := rfl

theorem bracket_self (f : K[X]) : bracket f f = 0 := by
  rw [bracket_apply, mul_comm, sub_self]

theorem bracket_order (f : K[X]) {g : K[X]} {n : ℕ} {a : K}
    (h : (X - C a) ^ n ∣ g) :
    (X - C a) ^ (n - 1) ∣ bracket f g := by
  rw [bracket_apply]
  exact ((pow_sub_one_dvd_derivative_of_pow_dvd h).mul_right f).sub
    (((pow_dvd_pow _ (Nat.sub_le n 1)).trans h).mul_right _)

theorem image_drop {M : Type*} [AddCommGroup M] [Module K M]
    (V : Submodule K M) [FiniteDimensional K V] (A : M →ₗ[K] M)
    {f : M} (hf : f ∈ V) (h0 : f ≠ 0) (e : A f = 0) :
    finrank K (V.map A) < finrank K V := by
  let T := A.domRestrict V
  let x : V := ⟨f,hf⟩
  have hx : x ∈ ker T := mem_ker.mpr e
  have he : (⟨x,hx⟩ : ker T) ≠ 0 := fun a => h0 (congrArg (fun v : ker T => v.val.val) a)
  let _ : Nontrivial (ker T) := ⟨⟨_,_,he⟩⟩
  have hpos : 0 < finrank K (ker T) := Module.finrank_pos
  have hr := T.finrank_range_add_finrank_ker
  have eq : range T = V.map A := by
    ext y
    simp [T, Submodule.mem_map]
  rw [eq] at hr
  omega

def ordinaryAt (V : Submodule K K[X]) (a : K) : Prop :=
  ∀ g ∈ V, (X - C a) ^ finrank K V ∣ g → g = 0

variable [CharZero K]

theorem bracket_zero (f g : K[X]) {a : K} (hf : ¬f.IsRoot a) (hg : g.IsRoot a)
    (e : bracket f g = 0) : g = 0 := by
  by_contra h
  apply hf
  apply isRoot_of_isRoot_of_dvd_derivative_mul h _ hg
  rw [bracket_apply, sub_eq_zero] at e
  exact ⟨_, e⟩

theorem ordinary_cofinite (V : Submodule K K[X]) [FiniteDimensional K V] :
    ∀ᶠ a in cofinite, ordinaryAt V a := by
  suffices h : ∀ n : ℕ, ∀ W : Submodule K K[X], ∀ [FiniteDimensional K W],
      finrank K W = n → ∀ᶠ a in cofinite, ordinaryAt W a from h _ _ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W hw hdim
    by_cases hex : ∃ f ∈ W, f ≠ 0
    · obtain ⟨f,hf,h0⟩ := hex
      have drop := image_drop W (bracket f) hf h0 (bracket_self f)
      have lower : ∀ᶠ a in cofinite, ordinaryAt (W.map (bracket f)) a :=
        ih _ (drop.trans_eq hdim) _ rfl
      refine (lower.and (eventually_cofinite_not_isRoot h0)).mono ?_
      intro a ha g hg hv
      have hroot : g.IsRoot a := dvd_iff_isRoot.mp
        ((show X - C a ∣ (X - C a) ^ finrank K W from dvd_pow_self _ (by omega)).trans hv)
      have ht := ha.1 _ (Submodule.mem_map.mpr ⟨g,hg,rfl⟩)
        ((pow_dvd_pow _ (show finrank K (W.map (bracket f)) ≤ finrank K W - 1 by omega)).trans
          (bracket_order f hv))
      exact bracket_zero f g ha.2 hroot ht
    · exact Eventually.of_forall fun _ g hg _ => Classical.byContradiction fun h => hex ⟨g,hg,h⟩

theorem joint_ordinary {ι : Type*} [Finite ι]
    (V : ι → Submodule K K[X]) [∀ i, FiniteDimensional K (V i)] :
    ∀ᶠ a in cofinite, ∀ i, ordinaryAt (V i) a :=
  eventually_all.mpr fun i => ordinary_cofinite (V i)

end
end BiranII
