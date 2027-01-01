import EPIEllipticBinaryUniformScalarTests

/-! Scalar vanishing after arbitrary extension of scalars, allowing each marked line its own finite linear combination of theta germs. -/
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


theorem ScalarKernel.extended (h : ScalarKernel q p a n N s)
    {v : Rows S n} (z : ∀ i, v i ∈ extendedLine S (germs q p (a⁻¹*p^i.val) N))
    (t : test X 1 (weights n s) v) : v = 0 :=
  span_test h.injective (combine_lines (U := fun i : Fin (n+1) =>
    germs q p (a⁻¹*p^i.val) N) z) t

end
end EPI.Elliptic.TateLine
