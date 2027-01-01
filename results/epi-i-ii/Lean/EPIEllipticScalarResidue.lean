import EPIEllipticScalarShift
import EPIEllipticScalarLocalProduct

/-! A change of lift of the fibre direction is exactly a change of companion on the original bundle. -/
namespace EPI.Elliptic.Scalar
open Polynomial
set_option autoImplicit false
noncomputable section
variable {K : Type*} [Field K] {n : ℕ} {s : PowerSeries K}
local notation "P₀" => PowerSeries K

open EPI.Incidence.Coble.TwoWeights
variable {u : ℕ → ℕ} {t c b : PowerSeries K}


theorem scaled_shift (t b : P₀) (x : Coords K n) :
    powerScale t (shift 1 b x) = shift 1 (t*b) (powerScale t x) :=
  scale_shift t 1 b x

theorem lift_shift (t c b : P₀) (x : Coords K n) :
    tuple t (c+t*b) x = tuple t c (shift 1 b x) := by
  rw [tuple,tuple,scaled_shift,shift_comp,one_mul,one_mul]

theorem flag_affine (t b : P₀) (x : Coords K n) (h : Monotone u) :
    flag t (fun i => u i.val) (shift 1 b x) ↔ flag t (fun i => u i.val) x := by
  have v := shift_iff (I:=fun k => Ideal.span {t} ^ u k)
    (fun _ _ h' => Ideal.pow_le_pow_right (h h')) (1:P₀ˣ) b x
  change (∀ i : Fin (n+1), shift 1 b x i ∈ Ideal.span {t} ^ u i.val) ↔
    (∀ i : Fin (n+1), x i ∈ Ideal.span {t} ^ u i.val) at v
  simp only [Ideal.span_singleton_pow,Ideal.mem_span_singleton] at v
  exact v

end
end EPI.Elliptic.Scalar
