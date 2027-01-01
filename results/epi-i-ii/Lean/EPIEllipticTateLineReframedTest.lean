import EPIEllipticScalarNormalizedFrame

/-! Compare a section on a second curve with the Tate lines after a pointed substitution. Both frame factors can vary along the disc. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open PowerSeries Homogeneous
variable {K : Type*} [Field K] [CharZero K] [TopologicalSpace K]
    {q a b c p : Kˣ} {d n N : ℕ} {s : ℕ → ℤ}
local notation "P₀" => PowerSeries K
local notation "P₁" => PowerSeries (PowerSeries K)
variable {x y : P₁} {A W : Fin (n+1) → ℤ → K}
    {T V : Fin (n+1) → P₀}

open LinearMap Scalar
open scoped TensorProduct
variable [IsTopologicalRing K] [T2Space K]
    {S : Type*} [Field S] [Algebra K S]
    {f g : ℤ → K} {U Z : P₀}

variable {k : Type*} [Field k] {v : Rows k n} {φ : PowerSeries k →+* PowerSeries S}
  {g r : PowerSeries S}


theorem ScalarKernel.reframed (h : ScalarKernel q p a n N s) (w : Stair n s)
    (o : X ∣ φ X) (i : Function.Injective φ) (u : g ≠ 0) (b : constantCoeff r ≠ 0)
    (m : ∀ j, g * (φ (v j) * r^j.val) ∈ extendedLine S (germs q p (a⁻¹*p^j.val) N))
    (t : test X 1 (weights n s) v) : v = 0 := by
  have e := h.extended (fun j => adjusted_mem _ j.val (m j)) (t.reframe w φ o g r b)
  have x : Scalar.adjusted r ≠ 0 := by
    intro k
    have f := adjusted_value b
    rw [k,map_zero] at f
    exact zero_ne_one f
  funext j
  apply i
  rw [Pi.zero_apply,map_zero]
  have y : g * (φ (v j) * Scalar.adjusted r^j.val) = 0 := congrFun e j
  exact (mul_eq_zero.mp ((mul_eq_zero.mp y).resolve_left u)).resolve_right (pow_ne_zero _ x)

end
end EPI.Elliptic.TateLine
