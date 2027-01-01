import EPIEllipticScalarJetPrecision

/-! A finite comparison at each mark suffices. The same N + max(1, floor(n/2)) coefficients work at all admissible speeds. No agreement of the tails or of the linear combination in different rows is required. -/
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


variable {x : ℤ} {d : ℕ}

theorem ScalarKernel.at_cutoff (h : ScalarKernel q p a n N s)
    (w : Balanced n ((n:ℤ)-2*x) s) (cut : n+(s n).toNat ≤ d)
    (o : X ∣ φ X) (b : constantCoeff r ≠ 0)
    (m : ∀ j, ∃ y ∈ extendedLine S (germs q p (a⁻¹*p^j.val) N),
      X^d ∣ y - g * (φ (v j) * r^j.val) ∧ (y = 0 → v j = 0))
    (t : test X 1 (weights n s) v) : v = 0 := by
  choose y p₁ p₂ p₃ using m
  let z (j : Fin (n+1)) := y j * (C (constantCoeff r)⁻¹)^j.val
  have u : ∀ j, z j ∈ extendedLine S (germs q p (a⁻¹*p^j.val) N) := by
    intro j
    have v := (extendedLine S (germs q p (a⁻¹*p^j.val) N)).smul_mem
      ((constantCoeff r)⁻¹^j.val) (p₁ j)
    rw [smul_eq_C_mul,map_pow,mul_comm _ (y j)] at v
    exact v
  have z₀ : z = 0 := by
    apply h.extended u
    apply (t.reframe w.gentle.stair φ o g r b).perturb (fun i => (longest w i).trans cut)
    intro j
    have f := dvd_mul_of_dvd_left (p₂ j) ((C (constantCoeff r)⁻¹)^j.val)
    rw [sub_mul,mul_assoc g,mul_assoc (φ (v j)),← mul_pow] at f
    exact f
  have c : C (constantCoeff r)⁻¹ ≠ 0 := by
    intro q
    apply inv_ne_zero b
    simpa using congrArg constantCoeff q
  funext j
  exact p₃ j ((mul_eq_zero.mp (show z j = 0 from congrFun z₀ j)).resolve_right
    (pow_ne_zero _ c))

theorem ScalarKernel.finite (h : ScalarKernel q p a n N s)
    (w : Balanced n ((n:ℤ)-2*x) s) (e : (n:ℤ)-N=x)
    (o : X ∣ φ X) (b : constantCoeff r ≠ 0)
    (m : ∀ j, ∃ y ∈ extendedLine S (germs q p (a⁻¹*p^j.val) N),
      X^(precision n N) ∣ y - g * (φ (v j) * r^j.val) ∧ (y = 0 → v j = 0))
    (t : test X 1 (weights n s) v) : v = 0 :=
  h.at_cutoff w ((top_bound w e).trans (Nat.add_le_add_left (le_max_right _ _) _)) o b m t

end
end EPI.Elliptic.TateLine
