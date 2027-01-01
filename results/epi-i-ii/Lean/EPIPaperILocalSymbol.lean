import EPIPaperILocalPolynomial

/-! The polar test is required only on exact quotients by the moving linear factor. Its residue need only belong to a common upper bound. -/
namespace EPI.MovingZero
noncomputable section
set_option autoImplicit false
open Filter Module LinearMap BiranII
open scoped Polynomial
variable {K : Type*} [Field K] {a e k : ℕ}

namespace Binary
open Polynomial
variable (r : PowerSeries K) (a : ℕ) (T : Submodule K (Binary K))

def frame : Frame K T (PowerSeries K) a where
  π t := (read r a t).domRestrict T
  series := LinearMap.id
  faithful := Function.injective_id
  entries i := (row r i).domRestrict T
  expand t w := read_apply r a t w.val

def Polar (B : Submodule K K[X]) : Prop :=
  ∀ q : Binary K, (X-C r)*q ∈ T → fibre q ∈ B ∧ (fibre q = 0 → q = 0)

variable {r T a} {B : Submodule K K[X]}

theorem Polar.initial (h : Polar r T B) (d : e+k=a)
    (g : ordinaryAt B (PowerSeries.constantCoeff r)) (b : finrank K B ≤ k) :
    Function.Injective ((frame r a T).motion d).bottom := by
  intro x y f
  let w := x-y
  have u : w ∈ LinearMap.ker ((frame r a T).motion d).bottom := by
    exact LinearMap.mem_ker.mpr ((map_sub ((frame r a T).motion d).bottom x y).trans
      (sub_eq_zero.mpr f))
  obtain ⟨m,n⟩ := ((frame r a T).initial_kernel d w).mp u
  obtain ⟨q,z⟩ := (at_zero_iff r a w.val).mp m
  have v := h q (z ▸ w.property)
  have l : fibre q = 0 := by
    apply g (fibre q) v.1
    apply (shift_dvd _ _ _).mpr
    intro i hi
    rw [← residue r i q,← z]
    exact n i (hi.trans_le b)
  rw [v.2 l,mul_zero] at z
  exact sub_eq_zero.mp (Subtype.ext z)

theorem Polar.generic [FiniteDimensional K T] (h : Polar r T B) (v : finrank K B + e ≤ a)
    (g : ordinaryAt B (PowerSeries.constantCoeff r))
    (U : Submodule K (PowerSeries K)) [FiniteDimensional K U]
    (z : min (finrank K U) e ≤ finrank K (U.map ((frame r a T).jets e))) :
    ∀ᶠ t in cofinite, Function.Injective ((read r a t).domRestrict T) ∧
      min (finrank K U) e ≤ finrank K (U.map (T.map (read r a t)).mkQ) := by
  have d : e + (a-e) = a := by omega
  have i := h.initial d g (by omega)
  have c := ((frame r a T).motion d).rank_test i U z
  filter_upwards [c] with t l
  rw [← LinearMap.range_domRestrict]
  exact l

end Binary

end
end EPI.MovingZero
