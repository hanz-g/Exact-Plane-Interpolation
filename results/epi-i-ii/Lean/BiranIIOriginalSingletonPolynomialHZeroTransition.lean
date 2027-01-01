import BiranIIOriginalMovingSingletonProperShift
import BiranIIOriginalMovingOrderTransitionMajorant
import BiranIIOriginalSignedTransitionEulerBound

/-! Pure transition calculation extracted from the exact original proper singleton proof. The input is the literal original plane-system dimensions for each actual proper order, and the signed Euler values and endpoint inequalities read on its bounded original native line family. This separates the real and integer calculations from the dependent native X telescope; there is no asserted geometric endpoint. -/
namespace BiranII.OriginalSingletonPolynomialHZeroTransition
open EPI.Quartet EPI.Quartet.Cluster EPI.Quartet.Asymptotic EPI.Endpoint
open BiranII.OriginalMovingSingletonPlaneRank
open BiranII.OriginalMovingSingletonProperShift
open BiranII.OriginalClusterMovingSignedTransitionEndpoints
open BiranII.OriginalMovingOrderTransitionMajorant
open BiranII.OriginalSignedTransitionAdjointNorm
open BiranII.OriginalSignedTransitionEulerBound
open Filter Topology
open scoped BigOperators
set_option autoImplicit false
noncomputable section
universe u w z v
variable {k : Type u} [Field k] [CharZero k]
variable {I : Type w} [Fintype I] {J : Type z} [Fintype J]

theorem original_singleton_polynomial_HZero_transition
    (p : I ⊕ J → k × k) (o : J → Cluster k)
    (chosen : I)
    (hMoveConv : ∀ (n : I → ℕ) (w : J → Orders) (d h : ℕ),
      let F (b : ℕ) := EPI.Endpoint.dimensions p
        (actualOriginalMovingSingletonOrder n chosen b) o w (d+1)
      2*F (h+1) ≤ F h+F (h+2)+1)
    {T : Type v} (l : Filter T)
    (xT : T → Input I J) (x : Input I J)
    (hxT : ∀ t, xT t ∈ slice (Labels I J))
    (hxLim : Tendsto xT l (𝓝 x)) (hκx : 0 < kappa x)
    (hvx : 0 < x (.inl chosen))
    (r : T → ℝ) (hr : Tendsto r l atTop)
    (c A₀ : ℝ) (hc : 0 ≤ c) (hA₀ : 0 ≤ A₀)
    (n : T → I → ℕ) (nV : T → J → ℕ) (nH : T → J × Fin 3 → ℤ)
    (hNear : ∀ t i, |(actualSignedRetainedOrders (n t) (nV t) (nH t) i : ℝ) -
      r t * xT t i| ≤ c)

    (K : ℕ)
    (hKReal : kappa x + x (.inl chosen) + 4 < (K:ℝ)*(x (.inl chosen)/2))
    (Euler : Fin (2*K+1) → T → ℕ → ℤ)
    (hEulerExact : ∀ (δ : Fin (2*K+1)) (t : T) (d : ℕ),
      let n' := actualOriginalSignedProperOrderShift chosen (actualOriginalMovingOffset K δ) (n t)
      2*Euler δ t d = 2*((d+2).choose 2 : ℤ) -
        (∑ i : I ⊕ J, ((Sum.elim n' (nV t) : I ⊕ J → ℕ) i : ℤ) *
          (((Sum.elim n' (nV t) : I ⊕ J → ℕ) i : ℤ)+1)) -
        ∑ r : J × Fin 3, nH t r*(nH t r+1))
    (hEnds : ∀ (η : ℝ), 0 < η → ∀ᶠ t in l, ∀ (δ : Fin (2*K+1)) (d : ℕ),
      let n' := actualOriginalSignedProperOrderShift chosen (actualOriginalMovingOffset K δ) (n t)
      let w (j : J) : Orders :=
        ⟨nV t j,(nH t (j,0)).toNat,(nH t (j,1)).toNat,(nH t (j,2)).toNat⟩
      let s : ℝ := (d : ℝ) -
        (∑ i : I ⊕ J, (Sum.elim (fun i : I => xT t (.inl i)) (fun j : J => xT t (.inr (j,0)))) i *
          ((Sum.elim n' (nV t) : I ⊕ J → ℕ) i : ℝ)) -
        ∑ b : J × Fin 3, xT t (.inr (b.1,b.2.succ))*(nH t b : ℝ)
      let F := EPI.Endpoint.dimensions p n' o w (d+1)
      (s < 0 → F=0) ∧
      (kappa (xT t) + η ≤ s →
        F + BiranII.jetLength (Criteria.vector n' w) = BiranII.tri (d+1) ∧
        Euler δ t d = (F : ℤ))) :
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
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in l, 0 < r t ∧ ∀ d : ℕ,
      |(d : ℝ)-r t| ≤ A₀ → 0 < H₀ t d → 0 < H₁ t d →
      0 ≤ S t d ∧ S t d < kappa (xT t)+ε ∧
      2*(H₀ t d : ℝ)/r t ≤ S t d+xT t (.inl chosen)+ε := by
  classical
  intro u S w H₀ L H₁
  let label : Labels I J := .inl chosen
  let v₀ := x label
  let vT (t : T) := xT t label
  have hv₀ : 0 < v₀ := hvx
  change kappa x+v₀+4 < (K:ℝ)*(v₀/2) at hKReal
  let n' (δ : Fin (2*K+1)) (t : T) := actualOriginalSignedProperOrderShift chosen (actualOriginalMovingOffset K δ) (n t)
  let δ₀ : Fin (2*K+1) := ⟨K,by omega⟩
  have hShift₀ (t : T) :
      actualOriginalSignedProperOrderShift chosen (actualOriginalMovingOffset K δ₀) (n t) = n t := by
    change n' δ₀ t = n t
    funext i
    by_cases hi : i=chosen <;>
      simp [n',actualOriginalSignedProperOrderShift,actualOriginalMovingOffset,δ₀,hi]
  intro ε hε
  let η := min (ε/2) 1
  have hη : 0 < η := lt_min (by positivity) zero_lt_one
  have hηε : η ≤ ε/2 := min_le_left _ _
  have hη₁ : η ≤ 1 := min_le_right _ _
  let N : ℝ := Fintype.card (Labels I J)
  let B := A₀^2+N*(c+(K:ℝ))^2+3*A₀+2+N*(c+(K:ℝ))
  have hBN : 0 ≤ B := by dsimp [B,N]; positivity
  have hTK : Tendsto (fun t => kappa (xT t)) l (𝓝 (kappa x)) := by
    have hC : Continuous (fun y : Input I J => kappa y) := by unfold kappa; fun_prop
    exact hC.continuousAt.tendsto.comp hxLim
  have hTV : Tendsto vT l (𝓝 v₀) := tendsto_pi_nhds.mp hxLim label
  have hKL : ∀ᶠ t in l, 0 < kappa (xT t) := hTK.eventually (lt_mem_nhds hκx)
  have hKU : ∀ᶠ t in l, kappa (xT t) < kappa x+1 :=
    hTK.eventually (gt_mem_nhds (by linarith))
  have hVL : ∀ᶠ t in l, v₀/2 < vT t := hTV.eventually (lt_mem_nhds (by linarith only [hv₀]))
  have hVU : ∀ᶠ t in l, vT t < v₀+1 := hTV.eventually (gt_mem_nhds (by linarith))
  have hRPos : ∀ᶠ t in l, 0 < r t := hr.eventually (eventually_gt_atTop 0)
  have hRBig : ∀ᶠ t in l, (B+(K:ℝ)^2)/(ε/2) < r t :=
    hr.eventually (eventually_gt_atTop _)
  have hMlarge : ∀ᶠ t in l, 2*((K:ℝ)+c+1)/v₀ < r t :=
    hr.eventually (eventually_gt_atTop _)
  have hF := hEnds η hη
  filter_upwards [hF,hKL,hKU,hVL,hVU,hRPos,hRBig,hMlarge] with t hFt hKLt hKUt hVLt hVUt hRt hRBigT hMlargeT
  have hvT : 0 < vT t := by linarith only [hv₀,hVLt]
  have hCBound : kappa (xT t)+2*η+vT t ≤ (K:ℝ)*vT t := by
    have hh := mul_le_mul_of_nonneg_left hVLt.le (Nat.cast_nonneg K)
    nlinarith only [hKReal,hh,hKUt,hVUt,hη₁]
  have hErr : (B+(K:ℝ)^2)/r t ≤ ε/2 := by
    have hh := (div_lt_iff₀ (show 0 < ε/2 by positivity)).mp hRBigT
    exact (div_le_iff₀ hRt).mpr (by nlinarith only [hh])
  have hmReal : (K:ℝ) ≤ (n t chosen:ℝ) := by
    have hL := (div_lt_iff₀ hv₀).mp hMlargeT
    have hMul := mul_le_mul_of_nonneg_left hVLt.le hRt.le
    have hNearPt := (abs_le.mp (hNear t label)).1
    change -c ≤ ((n t chosen:ℤ):ℝ)-r t*vT t at hNearPt
    rw [Int.cast_natCast] at hNearPt
    nlinarith only [hL,hMul,hNearPt]
  let m₀ := n t chosen
  have hmK : K ≤ m₀ := by exact_mod_cast hmReal
  refine ⟨hRt,?_⟩
  intro d hd h₀ h₁
  have hE₀ := hFt δ₀ d
  rw [hShift₀ t] at hE₀
  have hSBase : (d:ℝ) -
    (∑ i : I ⊕ J, (Sum.elim (fun i : I => xT t (.inl i)) (fun j : J => xT t (.inr (j,0)))) i*((Sum.elim (n t) (nV t) : I ⊕ J → ℕ) i:ℝ)) -
    (∑ z : J × Fin 3, xT t (.inr (z.1,z.2.succ))*(nH t z:ℝ)) = S t d := by
    dsimp [S,u]
    ring
  have hS₀ : 0 ≤ S t d := by
    by_contra! hbad
    have hZ := hE₀.1 (by rw [hSBase]; exact hbad)
    change H₀ t d=0 at hZ
    omega
  have hS₁ : S t d < kappa (xT t)+η := by
    by_contra! hbad
    have hP := (hE₀.2 (by rw [hSBase]; exact hbad)).1
    change H₀ t d+L t=BiranII.tri (d+1) at hP
    change 0 < H₀ t d+L t-BiranII.tri (d+1) at h₁
    omega
  let lo := m₀-⌈(kappa (xT t)+η-S t d)/vT t⌉₊
  let hi := m₀+⌊(S t d+η)/vT t⌋₊+1
  have hCeilK : ⌈(kappa (xT t)+η-S t d)/vT t⌉₊ ≤ K := by
    have hCeil := Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr hS₁.le) hvT.le)
    have hh := mul_lt_mul_of_pos_right hCeil hvT
    rw [add_mul,div_mul_cancel₀ _ hvT.ne',one_mul] at hh
    have h : (⌈(kappa (xT t)+η-S t d)/vT t⌉₊:ℝ) ≤ (K:ℝ) := by
      apply le_of_mul_le_mul_right _ hvT
      linarith only [hh,hS₀,hCBound,hη]
    exact_mod_cast h
  obtain ⟨hLM,hMH,⟨hLoL,hLoU⟩,⟨hHiL,hHiU⟩,hLoRad,hHiRad⟩ :=
    original_moving_order_transition_endpoints (S t d) (kappa (xT t)) η (vT t) (K:ℝ)
      m₀ hvT hη hKLt.le hS₀ hS₁.le hCBound (hCeilK.trans hmK)
  obtain ⟨δL,_hOffL,hShiftL,hSumL⟩ :=
    actual_original_moving_singleton_signed_offset_readback (n t) chosen lo K hLoRad
  obtain ⟨δH,_hOffH,hShiftH,hSumH⟩ :=
    actual_original_moving_singleton_signed_offset_readback (n t) chosen hi K hHiRad
  let g (b : ℕ) := dimensions p (actualOriginalMovingSingletonOrder (n t) chosen b) o (w t) (d+1)
  have hConvG (b : ℕ) : 2*g (b+1) ≤ g b+g (b+2)+1 :=
    hMoveConv (n t) (w t) d b
  have hmEq : actualOriginalMovingSingletonOrder (n t) chosen m₀ = n t := by
    funext i
    by_cases hi : i=chosen
    · subst i
      simp [actualOriginalMovingSingletonOrder,m₀]
    · simp [actualOriginalMovingSingletonOrder,hi]
  have hGbase : g m₀=H₀ t d := by
    change dimensions p (actualOriginalMovingSingletonOrder (n t) chosen m₀) o (w t) (d+1) =
      dimensions p (n t) o (w t) (d+1)
    exact congrArg (fun N : I → ℕ => dimensions p N o (w t) (d+1)) hmEq
  have hRankAt (b : ℕ) (δ : Fin (2*K+1))
      (hShift : n' δ t = actualOriginalMovingSingletonOrder (n t) chosen b) :
      dimensions p (n' δ t) o (w t) (d+1)=g b :=
    congrArg (fun N : I → ℕ => dimensions p N o (w t) (d+1)) hShift
  let sδ (δ : Fin (2*K+1)) : ℝ := (d:ℝ) -
    (∑ i : I ⊕ J, (Sum.elim (fun i : I => xT t (.inl i)) (fun j : J => xT t (.inr (j,0)))) i*((Sum.elim (n' δ t) (nV t) : I ⊕ J → ℕ) i:ℝ)) -
    ∑ b : J × Fin 3, xT t (.inr (b.1,b.2.succ))*(nH t b:ℝ)
  have hProperSum (N : I → ℕ) :
      (∑ i : I ⊕ J, (Sum.elim (fun i : I => xT t (.inl i)) (fun j : J => xT t (.inr (j,0)))) i*((Sum.elim N (nV t) : I ⊕ J → ℕ) i:ℝ)) =
      (∑ i : I, xT t (.inl i)*(N i:ℝ)) +
      ∑ j : J, xT t (.inr (j,0))*(nV t j:ℝ) := by
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  have hSAt (b : ℕ) (δ : Fin (2*K+1))
      (hSum : ∀ x : I → ℝ,
        (∑ i, x i*(n' δ t i:ℝ)) = (∑ i, x i*(n t i:ℝ)) + x chosen*((b:ℝ)-(m₀:ℝ))) :
      sδ δ = S t d+vT t*((m₀:ℝ)-(b:ℝ)) := by
    change (d:ℝ) -
      (∑ i : I ⊕ J, (Sum.elim (fun i : I => xT t (.inl i)) (fun j : J => xT t (.inr (j,0)))) i*((Sum.elim (n' δ t) (nV t) : I ⊕ J → ℕ) i:ℝ)) -
      (∑ z : J × Fin 3, xT t (.inr (z.1,z.2.succ))*(nH t z:ℝ)) = _
    rw [hProperSum, hSum (fun i => xT t (.inl i))]
    dsimp [S,u,vT,label]
    rw [hProperSum]
    ring
  have hSLo := hSAt lo δL hSumL
  have hSHi := hSAt hi δH hSumH
  have hNeg := (hFt δH d).1 (by
    change sδ δH < 0
    rw [hSHi]
    linarith only [hHiU,hη])
  have hZero : g hi=0 := (hRankAt hi δH hShiftH).symm.trans hNeg
  have hPos := (hFt δL d).2 (by
    change kappa (xT t)+η ≤ sδ δL
    rw [hSLo]
    exact hLoL)
  let χ := Euler δL t d
  have hGχ : (g lo:ℤ)=χ := by
    have hEq := hPos.2
    change χ = (dimensions p (n' δL t) o (w t) (d+1):ℤ) at hEq
    rw [hRankAt lo δL hShiftL] at hEq
    exact hEq.symm
  have hχ := hEulerExact δL t d
  have hEuler := actual_original_signed_transition_euler_error
    (n' δL t) (nV t) (nH t) (xT t) (r t) A₀ (c+(K:ℝ)) d χ
      (hxT t).1 hχ hd
      (actual_original_moving_singleton_signed_shift_perturbation (n t) (nV t) (nH t) chosen K δL
        (xT t) (r t) c (hNear t))
  change |2*(χ:ℝ)-2*r t*((d:ℝ)-
      (∑ i : Labels I J, xT t i*(actualSignedRetainedOrders (n' δL t) (nV t) (nH t) i:ℝ))-
      kappa (xT t)/2)|≤B at hEuler
  rw [actual_original_signed_pair_readback] at hEuler
  have hSP : (d:ℝ) -
      ((∑ i : I ⊕ J, (Sum.elim (fun i : I => xT t (.inl i)) (fun j : J => xT t (.inr (j,0)))) i*((Sum.elim (n' δL t) (nV t) : I ⊕ J → ℕ) i:ℝ)) +
        ∑ z : J × Fin 3, xT t (.inr (z.1,z.2.succ))*(nH t z:ℝ)) = sδ δL := by
    dsimp [sδ]
    ring
  change |2*(χ:ℝ)-2*r t*((d:ℝ)-
      ((∑ i : I ⊕ J, (Sum.elim (fun i : I => xT t (.inl i)) (fun j : J => xT t (.inr (j,0)))) i*((Sum.elim (n' δL t) (nV t) : I ⊕ J → ℕ) i:ℝ)) +
        ∑ z : J × Fin 3, xT t (.inr (z.1,z.2.succ))*(nH t z:ℝ))-kappa (xT t)/2)|≤B at hEuler
  rw [hSP,hSLo] at hEuler
  have hEU := (abs_le.mp hEuler).2
  have hEulerU : 2*(χ:ℝ) ≤ 2*r t*(S t d+vT t*((m₀:ℝ)-(lo:ℝ))-kappa (xT t)/2)+B := by
    linarith only [hEU]
  have hBound := original_moving_order_corrected_affine_majorant g (fun _ => χ)
    m₀ lo hi (S t d) (kappa (xT t)) η (vT t) (r t) B K hRt hBN
      (Nat.cast_nonneg _) hLM hMH hConvG hLoRad hHiRad hLoU.le hHiL hZero hGχ hEulerU
  rw [hGbase] at hBound
  exact ⟨hS₀,hS₁.trans_le (by linarith only [hηε,hε]),
    by linarith only [hBound,hErr,hηε]⟩


end
end BiranII.OriginalSingletonPolynomialHZeroTransition
