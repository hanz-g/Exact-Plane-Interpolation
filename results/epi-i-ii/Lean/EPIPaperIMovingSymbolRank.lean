import EPIPaperIMovingLocalTest
import EPIPaperIBinaryOrdinaryRank

/-! The exact defect at the special fibre is the sum of the invisible binary kernel and the excess of the binary image over the number of kept rows. -/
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


open PowerSeries

namespace Frame
variable (R : Frame K W H a)

open scoped Polynomial

def SymbolAt (R : Frame K W H a) (p : ker (R.π 0) →ₗ[K] K[X]) (y : K) (k : ℕ) : Prop :=
  ∀ w : ker (R.π 0), ∀ j < k,
    coeff 0 (R.entries (j+1) w.val) = (Polynomial.taylor y (p w)).coeff j

variable {p : ker (R.π 0) →ₗ[K] K[X]} {y : K}

theorem symbol_eq (d : e+k=a) (h : R.SymbolAt p y k) :
    ((R.motion d).head 0).domRestrict (ker (R.π 0)) =
      (readTo (taylorRead y) k).comp p := by
  ext w i
  exact (R.leading (q:=i.val+1) (by omega) w.val).trans (h w i i.isLt)

theorem initial_dimension [FiniteDimensional K W] (d : e+k=a)
    (g : R.SymbolAt p y k) (h : ordinaryAt (range p) y) :
    finrank K (ker (R.motion d).bottom) =
      finrank K (ker p) + (finrank K (range p) - k) := by
  let A := (R.motion d).head 0
  have m : finrank K (ker (A.domRestrict (ker (R.π 0)))) =
      finrank K (ker (R.motion d).bottom) := by
    rw [ker_domRestrict,Motion.bottom,LinearMap.ker_prod]
    exact (Submodule.submoduleOfEquivInf _ _).finrank_eq
  have f := (A.domRestrict (ker (R.π 0))).finrank_range_add_finrank_ker
  rw [m] at f
  unfold A at f
  rw [R.symbol_eq d g,binary_rank p h] at f
  have r := p.finrank_range_add_finrank_ker
  omega

end Frame

end
end EPI.MovingZero
