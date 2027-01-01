import BiranIIOriginalSignedTransitionEulerBound
import EPI.EndpointPolynomial

/-! Pure exact original κ-special bound needed after the general moving-part estimate (11.5). On the same original polynomial dimensions and exact actual signed Euler/length data, the full max(s,κ/2) bound together with the strict special interval yields all of (11.6) at μ=κ. No moving mark or κ lower threshold. The native moving-part hypothesis remains a genuine required input, not a claimed geometric result. -/
namespace BiranII.OriginalKappaPolynomialSpecialBounds
open EPI.Quartet EPI.Quartet.Cluster EPI.Quartet.Asymptotic EPI.Endpoint
open BiranII.OriginalSignedTransitionAdjointNorm
open BiranII.OriginalSignedTransitionEulerBound
open Filter Topology
open scoped BigOperators
set_option autoImplicit false
noncomputable section
universe u w z v
variable {k : Type u} [Field k] [CharZero k]
variable {I : Type w} [Fintype I] {J : Type z} [Fintype J]

theorem original_kappa_polynomial_special_bounds
    (p : I ⊕ J → k × k) (o : J → Cluster k)
    {T : Type v} (l : Filter T)
    (xT : T → Input I J)
    (hxT : ∀ t, xT t ∈ slice (Labels I J))
    (r : T → ℝ) (hr : Tendsto r l atTop)
    (c A₀ : ℝ)
    (n : T → I → ℕ) (nV : T → J → ℕ) (nH : T → J × Fin 3 → ℤ)
    (hNear : ∀ t i, |(actualSignedRetainedOrders (n t) (nV t) (nH t) i : ℝ) -
      r t * xT t i| ≤ c)
    (Euler : T → ℕ → ℤ)
    (hEulerExact : ∀ t (d : ℕ),
      2*Euler t d = 2*((d+2).choose 2 : ℤ) -
        (∑ i : I ⊕ J, ((Sum.elim (n t) (nV t) : I ⊕ J → ℕ) i : ℤ) *
          (((Sum.elim (n t) (nV t) : I ⊕ J → ℕ) i : ℤ)+1)) -
        ∑ r : J × Fin 3, nH t r*(nH t r+1)) :
    let u (t : T) : ℝ :=
      (∑ i : I ⊕ J, (Sum.elim (fun i : I => xT t (.inl i)) (fun j : J => xT t (.inr (j,0)))) i *
        ((Sum.elim (n t) (nV t) : I ⊕ J → ℕ) i : ℝ)) +
      ∑ b : J × Fin 3, xT t (.inr (b.1,b.2.succ))*(nH t b : ℝ)
    let S (t : T) (d : ℕ) := (d : ℝ)-u t
    let w (t : T) (j : J) : Orders :=
      ⟨nV t j,(nH t (j,0)).toNat,(nH t (j,1)).toNat,(nH t (j,2)).toNat⟩
    let H₀ (t : T) (d : ℕ) := EPI.Endpoint.dimensions p (n t) o (w t) (d+1)
    let L (t : T) := BiranII.jetLength (Criteria.vector (n t) (w t))
    let H₁ (t : T) (d : ℕ) := H₀ t d+L t-BiranII.tri (d+1)
    (∀ t (d : ℕ), Euler t d = (BiranII.tri (d+1) : ℤ)-(L t : ℤ)) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ t in l, 0 < r t ∧ ∀ d : ℕ,
      |(d : ℝ)-r t| ≤ A₀ → 0 < H₀ t d → 0 < H₁ t d →
      0 ≤ S t d ∧ S t d < kappa (xT t)+ε ∧
      (H₀ t d : ℝ)/r t ≤ max (S t d) (kappa (xT t)/2)+ε) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in l, 0 < r t ∧ ∀ d : ℕ,
      |(d : ℝ)-r t| ≤ A₀ → 0 < H₀ t d → 0 < H₁ t d →
      0 ≤ S t d ∧ S t d < kappa (xT t)+ε ∧
      2*(H₀ t d : ℝ)/r t ≤ S t d+kappa (xT t)+ε ∧
      2*(H₁ t d : ℝ)/r t ≤ kappa (xT t)-S t d+kappa (xT t)+ε ∧
      ((2*H₀ t d+L t-BiranII.tri (d+1) : ℕ) : ℝ)/r t ≤
        kappa (xT t)/2+kappa (xT t)+ε := by
  classical
  intro u S w H₀ L H₁ hEulerLength hEps ε hε
  let N : ℝ := Fintype.card (Labels I J)
  let B := A₀^2+N*c^2+3*A₀+2+N*c
  have hG := hEps (ε/8) (by positivity)
  have hLarge : ∀ᶠ t in l, B/(ε/2) < r t := hr.eventually (eventually_gt_atTop _)
  filter_upwards [hG,hLarge] with t hGt hRtB
  have hRt : 0 < r t := hGt.1
  let v := kappa (xT t)
  have hErr : B/r t ≤ ε/2 := by
    have hh := (div_lt_iff₀ (show 0 < ε/2 by positivity)).mp hRtB
    apply (div_le_iff₀ hRt).mpr
    linarith only [hh]
  refine ⟨hRt,?_⟩
  intro d hd h₀ h₁
  obtain ⟨hS₀,hS₁,hMax⟩ := hGt.2 d hd h₀ h₁
  have hM : max (S t d) (kappa (xT t)/2) ≤ (S t d+v+ε/8)/2 := by
    apply max_le
    · change S t d ≤ (S t d+kappa (xT t)+ε/8)/2
      linarith only [hS₁]
    · change kappa (xT t)/2 ≤ (S t d+kappa (xT t)+ε/8)/2
      linarith only [hS₀,hε]
  have h0Bound : 2*(H₀ t d:ℝ)/r t ≤ S t d+v+ε/2 := by
    rw [mul_div_assoc]
    linarith only [hMax,hM,hε]
  let χ := Euler t d
  have hχ := hEulerExact t d
  have hE := actual_original_signed_transition_euler_error
    (n t) (nV t) (nH t) (xT t) (r t) A₀ c d χ (hxT t).1 hχ hd (hNear t)
  change |2*(χ : ℝ)-2*r t*((d : ℝ)-
    (∑ i, xT t i*(actualSignedRetainedOrders (n t) (nV t) (nH t) i : ℝ))-
      kappa (xT t)/2)| ≤ B at hE
  rw [actual_original_signed_pair_readback] at hE
  change |2*(χ : ℝ)-2*r t*(S t d-kappa (xT t)/2)| ≤ B at hE
  have hEL := (abs_le.mp hE).1
  have hLower : 2*r t*(S t d-kappa (xT t)/2)-B ≤ 2*(χ : ℝ) := by
    linarith only [hEL]
  have hDiv := div_le_div_of_nonneg_right hLower hRt.le
  have hMul : 2*r t*(S t d-kappa (xT t)/2)-B =
      r t*(2*S t d-kappa (xT t))-B := by ring
  rw [hMul,sub_div,mul_div_cancel_left₀ _ hRt.ne'] at hDiv
  have hχR : (χ : ℝ) = (BiranII.tri (d+1) : ℝ)-(L t : ℝ) := by
    exact_mod_cast hEulerLength t d
  have hTri : BiranII.tri (d+1) ≤ H₀ t d+L t := by
    change 0 < H₀ t d+L t-BiranII.tri (d+1) at h₁
    omega
  have h1R : (H₁ t d : ℝ) = (H₀ t d : ℝ)+(L t : ℝ)-(BiranII.tri (d+1) : ℝ) := by
    change ((H₀ t d+L t-BiranII.tri (d+1) : ℕ) : ℝ) = _
    rw [Nat.cast_sub hTri,Nat.cast_add]
  have hRel : 2*(H₁ t d : ℝ)/r t = 2*(H₀ t d : ℝ)/r t-2*(χ : ℝ)/r t := by
    rw [h1R,hχR]
    ring
  have h1Bound : 2*(H₁ t d : ℝ)/r t ≤ kappa (xT t)-S t d+v+ε := by
    rw [hRel]
    linarith only [h0Bound,hDiv,hErr]
  refine ⟨hS₀,hS₁.trans_le (by linarith only [hε]),by linarith only [h0Bound,hε],
    h1Bound,?_⟩
  have hΔ : 2*H₀ t d+L t-BiranII.tri (d+1) = H₀ t d+H₁ t d := by
    change _ = H₀ t d+(H₀ t d+L t-BiranII.tri (d+1))
    omega
  rw [hΔ,Nat.cast_add,add_div]
  rw [mul_div_assoc] at h0Bound h1Bound
  linarith only [h0Bound,h1Bound,hε]


end
end BiranII.OriginalKappaPolynomialSpecialBounds
