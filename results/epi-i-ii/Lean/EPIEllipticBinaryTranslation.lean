import EPIEllipticBinaryEvenProduct

/-! Evenness, support parity and the exchange under a half-period are stable under convolution. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
local notation "P₀" => PowerSeries K
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}


def Parity (a : ℤ) (f : ℤ → P₀) : Prop := ∀ j, ¬ Even (j-a) → f j = 0

def Slide (t n : ℕ) (f F : ℤ → P₀) : Prop :=
  ∀ d : ℤ, includePS K (F (d+n)) =
    (parameter K).val ^ ((t:ℤ)*(2*d+n)) * includePS K (f d)

theorem Parity.conv (p : Parity a f) (q : Parity b g) :
    Parity (a+b) (conv f g) := by
  intro j e
  unfold Binary.conv
  suffices h : (fun d => f d * g (j-d)) = fun _ => 0 by rw [h,tsum_zero]
  funext d
  by_cases c : Even (d-a)
  · rw [q (j-d) (by rw [Int.even_iff] at c e ⊢; omega),mul_zero]
  rw [p _ c,zero_mul]

theorem image_conv (p : Decay f) (q : Decay g) (d : ℤ) :
    HasSum (fun j => includePS K (f j) * includePS K (g (d-j)))
      (includePS K (conv f g d)) := by
  simpa only [map_mul,Function.comp_def] using (conv_sum p q d).map (includePS K) laurent_continuous

end
end EPI.Elliptic.Binary
