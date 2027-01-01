import EPIEllipticBinaryDecay

/-! The Fourier product is a convergent convolution. All rearrangements are over the coefficientwise topology. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}


def shear : ℤ × ℤ ≃ ℤ × ℤ where
  toFun y := (y.2,y.1-y.2)
  invFun y := (y.1+y.2,y.1)
  left_inv y := by ext <;> simp
  right_inv y := by ext <;> simp

def conv (f g : ℤ → PowerSeries K) (d : ℤ) := ∑' i, f i * g (d-i)

theorem conv_prod (a : Decay f) (b : Decay g) :
    Summable (fun y : ℤ × ℤ => f y.2 * g (y.1-y.2)) :=
  shear.summable_iff.mpr (a.prod b).summable

theorem conv_sum (a : Decay f) (b : Decay g) (d : ℤ) :
    HasSum (fun i => f i * g (d-i)) (conv f g d) :=
  ((conv_prod a b).prod_factor d).hasSum

theorem Decay.conv (a : Decay f) (b : Decay g) : Decay (conv f g) :=
  decay (conv_prod a b).prod

theorem conv_even (e : ∀ d, f (-d) = f d) (u : ∀ d, g (-d) = g d) (d : ℤ) :
    conv f g (-d) = conv f g d := by
  rw [conv,← (Equiv.neg ℤ).tsum_eq]
  apply tsum_congr
  intro i
  rw [Equiv.neg_apply,e,show -d - -i = -(d-i) by omega,u]

end
end EPI.Elliptic.Binary
