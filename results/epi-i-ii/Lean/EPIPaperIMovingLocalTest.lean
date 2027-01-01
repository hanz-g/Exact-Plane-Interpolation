import EPIPaperIMovingLeadingRow

/-! Assemble the special equations directly from the completed section at Q. The Taylor and pole blocks may be empty. -/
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

def jets (e : ℕ) : H →ₗ[K] (Fin e → K) :=
  LinearMap.pi fun i => R.read i.val

def motion (d : e+k=a) : Motion K W H (Fin e → K) k where
  proj := R.π
  jet i := R.read (a-(i.val+1))
  low := R.jets e
  head t := LinearMap.pi (fun i => R.divided (a-(i.val+1)) (i.val+1) t)
  tail t := LinearMap.pi (fun i => R.divided i.val (k+1) t)
  curve := R.curve
  first w := path_pi fun _ => R.polynomial _ _ w
  last w := path_pi fun _ => R.polynomial _ _ w
  mid_eq t w i := R.factor (i:=a-(i.val+1)) (q:=i.val+1) (by omega) t w
  low_eq t w := by
    funext i
    exact R.factor (i:=i.val) (q:=k+1) (by omega) t w

theorem initial (d : e+k=a) (w : W) :
    (R.motion d).bottom w =
    (R.π 0 w,fun i : Fin k => coeff 0 (R.entries (i.val+1) w)) := by
  refine Prod.ext rfl ?_
  funext i
  exact R.leading (q:=i.val+1) (by omega) w

theorem initial_kernel (d : e+k=a) (w : W) :
    w ∈ ker (R.motion d).bottom ↔
      R.π 0 w = 0 ∧ ∀ i < k, coeff 0 (R.entries (i+1) w) = 0 := by
  rw [LinearMap.mem_ker,R.initial d,Prod.mk_eq_zero]
  exact and_congr_right fun _ =>
    ⟨fun h i hi => congrFun h ⟨i,hi⟩,fun h => funext fun i => h i i.isLt⟩

end Frame

end
end EPI.MovingZero
