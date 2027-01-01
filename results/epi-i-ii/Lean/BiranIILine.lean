import BiranIIOrdinary
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Fin.Rev

/-! Binary forms of order n-1 in the coefficient chart (Fin n → K).
All changes below are genuine coordinate substitutions, not arbitrary linear
automorphisms of the n-dimensional representation. -/
namespace BiranII
open Module Polynomial Filter
noncomputable section
variable {K : Type*} [Field K] {n : ℕ}

def polynomialChart (K : Type*) [Field K] (n : ℕ) :
    (Fin n → K) →ₗ[K] K[X] :=
  (degreeLT K n).subtype.comp (degreeLTEquiv K n).symm.toLinearMap

theorem polynomialChart_injective :
    Function.Injective (polynomialChart K n) :=
  (Submodule.injective_subtype _).comp (degreeLTEquiv K n).symm.injective

theorem polynomialChart_dim (U : Submodule K (Fin n → K)) :
    finrank K (U.map (polynomialChart K n)) = finrank K U := by
  unfold polynomialChart
  rw [Submodule.map_comp, Submodule.finrank_map_subtype_eq, LinearEquiv.finrank_map_eq]

theorem polynomialChart_coeff (x : Fin n → K) (j : Fin n) :
    (polynomialChart K n x).coeff j = x j :=
  congrFun ((degreeLTEquiv K n).apply_symm_apply x) j

def taylorLT (a : K) (n : ℕ) : degreeLT K n ≃ₗ[K] degreeLT K n where
  toFun p := ⟨taylor a p.val, mem_degreeLT.mpr (by rw [degree_taylor]; exact mem_degreeLT.mp p.property)⟩
  invFun p := ⟨taylor (-a) p.val, mem_degreeLT.mpr (by rw [degree_taylor]; exact mem_degreeLT.mp p.property)⟩
  left_inv p := Subtype.ext (by change taylor (-a) (taylor a p.val) = p.val
                                rw [taylor_taylor,neg_add_cancel,taylor_zero])
  right_inv p := Subtype.ext (by change taylor a (taylor (-a) p.val) = p.val
                                 rw [taylor_taylor,add_neg_cancel,taylor_zero])
  map_add' p q := Subtype.ext (map_add _ p.val q.val)
  map_smul' c p := Subtype.ext (map_smul _ c p.val)

def shift (a : K) (n : ℕ) : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
  ((degreeLTEquiv K n).symm.trans (taylorLT a n)).trans (degreeLTEquiv K n)

theorem shift_coeff (a : K) (x : Fin n → K) (j : Fin n) :
    shift a n x j = (taylor a (polynomialChart K n x)).coeff j := rfl

theorem shift_dvd (a : K) (p : K[X]) (m : ℕ) :
    (X - C a) ^ m ∣ p ↔ ∀ j < m, (taylor a p).coeff j = 0 := by
  rw [← X_pow_dvd_iff]
  constructor
  · rintro ⟨q,rfl⟩
    rw [taylor_mul,taylor_pow,taylor_X_sub_C]
    exact dvd_mul_right _ _
  · rintro ⟨q,h⟩
    have eq := congrArg (taylor (-a)) h
    rw [taylor_taylor,neg_add_cancel,taylor_zero,taylor_mul,taylor_pow,taylor_X,
      map_neg,← sub_eq_add_neg] at eq
    exact ⟨_,eq⟩

def ordinaryZero (U : Submodule K (Fin n → K)) : Prop :=
  ∀ x ∈ U, (∀ i : Fin n, i.val < finrank K U → x i = 0) → x = 0

theorem binary_dimension (U : Submodule K (Fin n → K)) :
    finrank K U ≤ n := by
  simpa using U.finrank_le

theorem ordinary_shift (U : Submodule K (Fin n → K)) (a : K)
    (h : ordinaryAt (U.map (polynomialChart K n)) a) :
    ordinaryZero (U.map (shift a n).toLinearMap) := by
  rintro _ ⟨x,hx,rfl⟩ hzero
  have hpoly := h (polynomialChart K n x) (Submodule.mem_map.mpr ⟨x,hx,rfl⟩)
  rw [polynomialChart_dim, shift_dvd] at hpoly
  rw [LinearEquiv.finrank_map_eq] at hzero
  have e := hpoly fun j hj => hzero ⟨j,hj.trans_le (binary_dimension U)⟩ hj
  have ex := polynomialChart_injective (e.trans (map_zero _).symm)
  rw [ex,map_zero]

theorem ordinary_shifts [CharZero K] (U : Submodule K (Fin n → K)) :
    ∀ᶠ a in cofinite, ordinaryZero (U.map (shift a n).toLinearMap) :=
  (ordinary_cofinite (U.map (polynomialChart K n))).mono fun a h => ordinary_shift U a h

def initialRows (U : Submodule K (Fin n → K)) :
    U →ₗ[K] (Fin (finrank K U) → K) where
  toFun x i := x.val (i.castLE (binary_dimension U))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem initial_bijective (U : Submodule K (Fin n → K)) (h : ordinaryZero U) :
    Function.Bijective (initialRows U) := by
  have hinj : Function.Injective (initialRows U) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    apply Subtype.ext
    exact h x.val x.property fun i hi => congrFun hx ⟨i.val,hi⟩
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := initialRows U) (by simp)).mp hinj⟩

theorem pivot_vector (U : Submodule K (Fin n → K)) (h : ordinaryZero U)
    (i : Fin n) (hi : i.val < finrank K U) :
    ∃ x ∈ U, x i = 1 ∧ ∀ j : Fin n, j.val < i.val → x j = 0 := by
  obtain ⟨x,hx⟩ := (initial_bijective U h).2 (fun j => if j.val = i.val then 1 else 0)
  refine ⟨x.val,x.property,?_,?_⟩
  · exact (congrFun hx ⟨i.val,hi⟩).trans (ite_eq_left rfl)
  · intro j hj
    exact (congrFun hx ⟨j.val,hj.trans hi⟩).trans (ite_eq_right (ne_of_lt hj))

end
end BiranII
