import BiranIIOriginalMuTwoDisjunctionPolynomialTest
import EPI.CriteriaCommon
import EPI.AsymptoticLimits

/-! The original finite polynomial-to-asymptotic receiver, isolated
from the native marked-scheme telescope. Every signed selector and
both strict margins use exactly the full μ bounds of the native
uniform theorem; the actual near surface is supplied by the next
native caller. No extra generic rank hypothesis. -/
namespace BiranII.OriginalFullMuPolynomialAsymptotic
open BiranII EPI.Quartet EPI.Quartet.Cluster EPI.Quartet.Criteria EPI.Quartet.Asymptotic
open EPI.Endpoint EPI.Matching EPI.Collision EPIShared.ActualAtSitesMatrix
open BiranII.OriginalClusterOrderAtSigned BiranII.OriginalSignedTransitionAdjointNorm
open BiranII.OriginalSignedTransitionCriticalInputs
open Filter Topology
open scoped BigOperators
set_option autoImplicit false
noncomputable section
universe u w z v
variable {k : Type u} [Field k] [CharZero k]
variable {I : Type w} [Fintype I] {J : Type z} [Fintype J]
theorem original_full_mu_polynomial_asymptotic
    (p : I ⊕ J → k × k) (hp : Function.Injective p)
    {T : Type v} (l : Filter T)
    (q : T → J → Cluster k) (n : T → I → ℕ)
    (hR : ∀ t, 0 < EPI.Quartet.Asymptotic.radius (totalWeight (n t) (q t)))
    (hr : Tendsto (fun t => EPI.Quartet.Asymptotic.radius (totalWeight (n t) (q t))) l atTop)
    (x : Input I J)
    (hLim : Tendsto (fun t => transform (unit (totalWeight (n t) (q t)))) l (𝓝 x))
    (hκ : 0 < kappa x) (hPos : ∀ j, 0 < excess x j)
    (hMargin : kappa x+2*min 1 (kappa x) < (∑ j, excess x j) ∨
      ∃ h : J, kappa x+min 1 (kappa x) < excess x h)
    (hUniform :
      let A₀ : ℝ := (Fintype.card (Labels I J) : ℝ)+3
      let r (t : T) := EPI.Quartet.Asymptotic.radius (totalWeight (n t) (q t))
      let xT (t : T) := transform (unit (totalWeight (n t) (q t)))
      let Sel (t : T) := {z : Finset (Odd (q t)) × Finset (Odd (q t)) × Finset (Even (q t)) //
          Disjoint z.1 z.2.1}
      let δ (t : T) (z : Sel t) (j : J) : ℤ := by
        classical
        exact if lowers (q t) z.val.2.1 j then -1 else
          if raises (q t) z.val.1 z.val.2.2 j then 1 else 0
      let nV (t : T) (z : Sel t) (j : J) : ℕ := (((q t j).v.l : ℤ)+δ t z j).toNat
      let nH (t : T) (z : Sel t) (b : J × Fin 3) : ℤ :=
        (![ ((q t b.1).v.p : ℤ),((q t b.1).v.q : ℤ),((q t b.1).v.r : ℤ)] : Fin 3 → ℤ) b.2 -
          δ t z b.1
      let w (t : T) (z : Sel t) := orderAt (q t) z.val.1 z.val.2.1 z.val.2.2
      let H₀ (t : T) (z : Sel t) (d : ℕ) := EPI.Endpoint.dimensions p (n t) (q t) (w t z) (d+1)
      let L (t : T) (z : Sel t) := BiranII.jetLength (Criteria.vector (n t) (w t z))
      let H₁ (t : T) (z : Sel t) (d : ℕ) := H₀ t z d+L t z-BiranII.tri (d+1)
      let S (t : T) (z : Sel t) (d : ℕ) :=
        (d : ℝ)-(∑ i, xT t i*(actualSignedRetainedOrders (n t) (nV t z) (nH t z) i : ℝ))
      let Bound (ε : ℝ) (t : T) (z : Sel t) : Prop := ∀ d : ℕ,
        |(d : ℝ)-r t| ≤ A₀ → 0 < H₀ t z d → 0 < H₁ t z d →
        0 ≤ S t z d ∧ S t z d < kappa (xT t)+ε ∧
        2*(H₀ t z d : ℝ)/r t ≤ S t z d+min 1 (kappa (xT t))+ε ∧
        2*(H₁ t z d : ℝ)/r t ≤ kappa (xT t)-S t z d+min 1 (kappa (xT t))+ε ∧
        ((2*H₀ t z d+L t z-BiranII.tri (d+1) : ℕ) : ℝ)/r t ≤ kappa (xT t)/2+min 1 (kappa (xT t))+ε
      ∀ ε : ℝ, 0 < ε → ∀ᶠ t in l, ∀ z : Sel t, Bound ε t z)
    (F : Type*) [Field F] [CharZero F] :
    ∀ᶠ t in l, Simultaneous F (totalWeight (n t) (q t)) := by
  classical
  let r (t : T) := EPI.Quartet.Asymptotic.radius (totalWeight (n t) (q t))
  let xT (t : T) := transform (unit (totalWeight (n t) (q t)))
  let A₀ : ℝ := (Fintype.card (Labels I J) : ℝ)+3
  obtain ⟨ε,hε,hMarginε⟩ : ∃ ε : ℝ, 0 < ε ∧
      (kappa x+2*min 1 (kappa x)+3*ε < (∑ j, excess x j) ∨
        ∃ h : J, kappa x+min 1 (kappa x)+6*ε < excess x h) := by
    rcases hMargin with hs|⟨h,hh⟩
    · refine ⟨((∑ j, excess x j)-(kappa x+2*min 1 (kappa x)))/6,?_ ,Or.inl ?_⟩ <;>
        linarith only [hs]
    · refine ⟨(excess x h-(kappa x+min 1 (kappa x)))/12,?_,Or.inr ⟨h,?_⟩⟩ <;>
        linarith only [hh]
  have hTK : Tendsto (fun t => kappa (xT t)) l (𝓝 (kappa x)) := by
    have hc : Continuous (fun y : Input I J => kappa y) := by
      unfold kappa
      fun_prop
    exact hc.continuousAt.tendsto.comp hLim
  have hTE (j : J) : Tendsto (fun t => excess (xT t) j) l (𝓝 (excess x j)) :=
    (continuous_excess j).continuousAt.tendsto.comp hLim
  have hκev : ∀ᶠ t in l, 0 < kappa (xT t) := hTK.eventually (lt_mem_nhds hκ)
  have hTM : Tendsto (fun t => min 1 (kappa (xT t))) l (𝓝 (min 1 (kappa x))) := by
    have hc : Continuous (fun y : Input I J => min 1 (kappa y)) := by
      unfold kappa
      fun_prop
    exact hc.continuousAt.tendsto.comp hLim
  have hMev : ∀ᶠ t in l,
      kappa (xT t)+2*min 1 (kappa (xT t))+3*ε ≤ (∑ j, excess (xT t) j) ∨
        ∃ h : J, kappa (xT t)+min 1 (kappa (xT t))+6*ε < excess (xT t) h := by
    rcases hMarginε with hs|⟨h,hh⟩
    · have hES : Tendsto (fun t => ∑ j, excess (xT t) j) l (𝓝 (∑ j, excess x j)) :=
        tendsto_finsetSum _ fun j _ => hTE j
      have hML : Tendsto (fun t => kappa (xT t)+2*min 1 (kappa (xT t))+3*ε) l
          (𝓝 (kappa x+2*min 1 (kappa x)+3*ε)) :=
        (hTK.add (tendsto_const_nhds.mul hTM)).add tendsto_const_nhds
      exact (hML.eventually_lt hES hs).mono fun _ ht => Or.inl ht.le
    · have hML : Tendsto (fun t => kappa (xT t)+min 1 (kappa (xT t))+6*ε) l
          (𝓝 (kappa x+min 1 (kappa x)+6*ε)) :=
        (hTK.add hTM).add tendsto_const_nhds
      exact (hML.eventually_lt (hTE h) hh).mono fun _ ht => Or.inr ⟨h,ht⟩
  have hAbove : ∀ᶠ t in l, ∀ j, 8/r t < excess (xT t) j := by
    apply eventually_all.mpr
    intro j
    exact (negligible hr 8).eventually_lt (hTE j) (hPos j)
  have hErr : ∀ᶠ t in l, 14*(Fintype.card J : ℝ)/r t < ε :=
    (negligible hr (14*(Fintype.card J : ℝ))).eventually_lt tendsto_const_nhds hε
  have hFour : ∀ᶠ t in l, 4/r t < ε :=
    (negligible hr 4).eventually_lt tendsto_const_nhds hε
  have hLarge : ∀ᶠ t in l, 2 < r t := hr.eventually (eventually_gt_atTop 2)
  have hAll := hUniform ε hε
  filter_upwards [hκev,hMev,hAbove,hErr,hFour,hLarge,hAll] with t hκt hMt htE hEt h4t hLt htB
  have hRt : 0 < r t := hR t
  have hEach (j : J) : 0 ≤ excess (xT t) j :=
    (div_nonneg (by norm_num : (0 : ℝ) ≤ 8) hRt.le).trans (htE j).le
  have hHeights : Heights (q t) := by
    intro j _hj
    have hh := actual_original_transformed_height_error (n t) (q t) (r t) hRt j
    change |((q t j).v.core.h : ℝ)-r t*excess (xT t) j| ≤ 4 at hh
    have h8 := (div_lt_iff₀ hRt).mp (htE j)
    have hH : (4 : ℝ) ≤ ((q t j).v.core.h : ℝ) := by
      linarith only [(abs_le.mp hh).1,h8]
    exact_mod_cast hH
  have hTest (d : ℕ) (hd : |(d : ℝ)-r t| ≤ A₀) : PolynomialTest p (n t) (q t) d :=
    actual_original_mu_two_disjunction_polynomial_test p (n t) (q t) d (r t) ε
      (min 1 (kappa (xT t))) hRt hε hHeights hEt.le h4t.le hκt.le hEach hMt
      (fun A B C hAB h0 h1 => htB ⟨(A,B,C),hAB⟩ d hd h0 h1)
  obtain ⟨k₀,hk⟩ := critical_exists (jetLength (totalWeight (n t) (q t)))
  have hCr := actual_original_critical_degree_radius_bound (totalWeight (n t) (q t)) k₀ hk
  cases k₀ with
  | zero =>
    have hLow : r t-2 < (0 : ℝ) := hCr.1
    exfalso
    linarith only [hLow,hLt]
  | succ k₀ =>
    have hD₀ : |(k₀ : ℝ)-r t| ≤ A₀ := hCr.2.2 k₀ (Or.inl rfl)
    have hD₁ : |((k₀+1 : ℕ) : ℝ)-r t| ≤ A₀ := hCr.2.2 (k₀+1) (Or.inr rfl)
    have hLo := polynomial_gluing p (n t) (q t) k₀ hp (hTest k₀ hD₀) F
    have hHi := polynomial_gluing p (n t) (q t) (k₀+1) hp (hTest (k₀+1) hD₁) F
    exact critical_principal (K := F) hk
      ⟨(genericExact_iff_primeTest (K := F) _ _).mp hLo,
        fun _ => (genericExact_iff_primeTest (K := F) _ _).mp hHi⟩

end
end BiranII.OriginalFullMuPolynomialAsymptotic
