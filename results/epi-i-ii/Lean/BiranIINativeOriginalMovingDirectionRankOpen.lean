import BiranIINativeOriginalMovingDirectionGenericRank
import EPI.RankLocus

/-! The actual moving first-direction rank bound specializes to a single
nonempty principal open of the original slope line with the same fixed
native weighted sections and actual marked fat quotient. Use all minors
to prove equality of generic and actual point ranks, not only one-sided
semicontinuity. -/
namespace BiranII.NativeOriginalMovingDirectionRankOpen
open EPIOneMarkedRees EPI.Incidence.Coble.PlaneBlowup
open BiranII.NativeOriginalMovingDirectionTaylorDerivative
open BiranII.NativeOriginalMovingDirectionGenericRank
open BiranII.NativeOriginalFirstDirectionStrictQuotient
open EPIShared.MarkedRankOpen BiranII Module LinearMap
open scoped BigOperators Matrix
set_option autoImplicit false
noncomputable section
universe u w
variable {k : Type u} [Field k]
variable {J : Type w} [Fintype J]

abbrev DirectionRowIndex (n : ℕ) := Σ j : Fin n, Fin (j.val+1)

def nativeMovingDirectionMatrix (p : k × k) (i : Fin 2) (ℓ n : ℕ)
    (f : J → R k) : Matrix (DirectionRowIndex n) J (Polynomial k) :=
  fun a j => slopeHasseRow (strict p i ℓ (f j)) a.2.val a.2.rev.val

theorem nativeMovingDirectionMatrix_kernel_rows
    {F : Type u} [Field F] (p : k × k) (i : Fin 2) (ℓ n : ℕ)
    (f : J → R k) (g : Polynomial k →+* F) (x : J → F) :
    x ∈ ker ((nativeMovingDirectionMatrix p i ℓ n f).map g).mulVecLin ↔
      ∀ a b : ℕ, a+b<n →
        ∑ j, g (slopeHasseRow (strict p i ℓ (f j)) a b) * x j = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h a b hab
    let e : Fin n := ⟨a+b,hab⟩
    let l : Fin (e.val+1) := ⟨a,(by omega : a < a+b+1)⟩
    have hl : l.rev.val = b := by
      have h₀ := rev_total l
      change a+l.rev.val=a+b at h₀
      omega
    have hz := congrFun h ⟨e,l⟩
    rw [Matrix.mulVecLin_apply,Matrix.mulVec_apply_eq_sum] at hz
    change ∑ j, g (slopeHasseRow (strict p i ℓ (f j)) a l.rev.val) * x j = 0 at hz
    rwa [hl] at hz
  · intro h
    funext a
    rw [Matrix.mulVecLin_apply,Matrix.mulVec_apply_eq_sum]
    exact h a.2.val a.2.rev.val (by rw [rev_total a.2]; exact a.1.isLt)

/-- Actual pointwise jet kernel on exactly this fixed roster, not an
unidentified specialization matrix. -/
theorem actual_native_moving_direction_point_kernel
    (p : k × k) (i : Fin 2) (ℓ n : ℕ) (f : J → R k)
    (hOrder : ∀ j, f j ∈ markedIdeal p ^ ℓ) (t : k) (x : J → k) :
    x ∈ ker ((nativeMovingDirectionMatrix p i ℓ n f).map (Polynomial.evalRingHom t)).mulVecLin ↔
      directionJetZero p i t n
        (nativeMovingDirectionFamilyCoefficient p i ℓ f hOrder (fun j => Polynomial.C (x j)) t) := by
  rw [nativeMovingDirectionMatrix_kernel_rows,
    actual_native_moving_direction_family_jet_iff p i ℓ n f hOrder (fun j => Polynomial.C (x j)) t]
  have e (a b : ℕ) :
      (nativeMovingDirectionFamilyRow p i ℓ f (fun j => Polynomial.C (x j)) a b).eval t =
        ∑ j, (slopeHasseRow (strict p i ℓ (f j)) a b).eval t * x j := by
    simp only [nativeMovingDirectionFamilyRow,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact mul_comm _ _
  constructor
  · intro h a b hab
    rw [e]
    exact h a b hab
  · intro h a b hab
    exact (e a b).symm.trans (h a b hab)

section Generic
variable {L : Type u} [Field L] [Algebra (Polynomial k) L] [IsFractionRing (Polynomial k) L]

omit [IsFractionRing (Polynomial k) L] in
theorem actual_native_moving_direction_generic_matrix_kernel
    (p : k × k) (i : Fin 2) (ℓ n : ℕ) (f : J → R k) :
    ker ((nativeMovingDirectionMatrix p i ℓ n f).map (algebraMap (Polynomial k) L)).mulVecLin =
      orderFlag (genericDirectionLayer (L := L) p i ℓ f) n := by
  ext x
  simp only [nativeMovingDirectionMatrix_kernel_rows,actual_genericDirection_flag_iff,genericDirectionRow]

theorem actual_native_moving_direction_slope_rank_open
    (p : k × k) (i : Fin 2) (ℓ n : ℕ) (f : J → R k) :
    ∃ d : Polynomial k, d ≠ 0 ∧ ∀ t : k, d.eval t ≠ 0 →
      ((nativeMovingDirectionMatrix p i ℓ n f).map (Polynomial.evalRingHom t)).rank =
        ((nativeMovingDirectionMatrix p i ℓ n f).map (algebraMap (Polynomial k) L)).rank := by
  classical
  let M := nativeMovingDirectionMatrix p i ℓ n f
  let g := algebraMap (Polynomial k) L
  let r := (M.map g).rank
  obtain ⟨rows,cols,hminor⟩ := (le_rank_iff_minor (r := r) M g).mp le_rfl
  let d := (M.submatrix rows cols).det
  have hd : d ≠ 0 := by
    intro h0
    apply hminor
    change g d = 0
    rw [h0,map_zero]
  refine ⟨d,hd,fun t hdt => ?_⟩
  apply le_antisymm
  · let s := (M.map (Polynomial.evalRingHom t)).rank
    obtain ⟨r',c',h'⟩ := (le_rank_iff_minor (r := s) M (Polynomial.evalRingHom t)).mp le_rfl
    have h'0 : (M.submatrix r' c').det ≠ 0 := by
      intro h0
      exact h' (by rw [h0,map_zero])
    have h'g : g (M.submatrix r' c').det ≠ 0 :=
      (map_ne_zero_iff g (IsFractionRing.injective (Polynomial k) L)).mpr h'0
    exact (le_rank_iff_minor (r := s) M g).mpr ⟨r',c',h'g⟩
  · exact (le_rank_iff_minor (r := r) M (Polynomial.evalRingHom t)).mpr ⟨rows,cols,hdt⟩

/-- Pointwise dimensions agree with the generic kernel on this same
nonempty principal slope chart. -/
theorem actual_native_moving_direction_slope_kernel_open
    (p : k × k) (i : Fin 2) (ℓ n : ℕ) (f : J → R k) :
    ∃ d : Polynomial k, d ≠ 0 ∧ ∀ t : k, d.eval t ≠ 0 →
      Module.finrank k (ker ((nativeMovingDirectionMatrix p i ℓ n f).map
        (Polynomial.evalRingHom t)).mulVecLin) =
      Module.finrank L (orderFlag (genericDirectionLayer (L := L) p i ℓ f) n) := by
  obtain ⟨d,hd,he⟩ := actual_native_moving_direction_slope_rank_open (L := L) p i ℓ n f
  refine ⟨d,hd,fun t ht => ?_⟩
  let M := nativeMovingDirectionMatrix p i ℓ n f
  have hs := ((M.map (Polynomial.evalRingHom t)).mulVecLin).finrank_range_add_finrank_ker
  have hg := ((M.map (algebraMap (Polynomial k) L)).mulVecLin).finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin,Module.finrank_pi] at hs hg
  have hr := he t ht
  change (M.map (Polynomial.evalRingHom t)).rank = (M.map (algebraMap (Polynomial k) L)).rank at hr
  rw [← actual_native_moving_direction_generic_matrix_kernel p i ℓ n f]
  change Module.finrank k (ker (M.map (Polynomial.evalRingHom t)).mulVecLin) =
    Module.finrank L (ker (M.map (algebraMap (Polynomial k) L)).mulVecLin)
  omega
end Generic

/-- Original (11.3) for the fixed native section coefficient roster on a nonempty principal open
of actual slopes, with one open valid for all three adjacent order tests. This does not identify
an arbitrary original marked surface's full global sections with the roster. -/
theorem actual_native_moving_direction_pointwise_discrete_convex
    [CharZero k] (p : k × k) (i : Fin 2) (ℓ n : ℕ) (f : J → R k)
    (hOrder : ∀ j, f j ∈ markedIdeal p ^ ℓ) :
    ∃ d : Polynomial k, d ≠ 0 ∧ (∃ t : k, d.eval t ≠ 0) ∧
      ∀ t : k, d.eval t ≠ 0 →
      2 * Module.finrank k (ker ((nativeMovingDirectionMatrix p i ℓ (n+1) f).map
        (Polynomial.evalRingHom t)).mulVecLin) ≤
      Module.finrank k (ker ((nativeMovingDirectionMatrix p i ℓ n f).map
        (Polynomial.evalRingHom t)).mulVecLin) +
      Module.finrank k (ker ((nativeMovingDirectionMatrix p i ℓ (n+2) f).map
        (Polynomial.evalRingHom t)).mulVecLin) + 1 := by
  let _ : Infinite k := Infinite.of_injective Nat.cast Nat.cast_injective
  obtain ⟨d₀,h₀,e₀⟩ := actual_native_moving_direction_slope_kernel_open (L := FractionRing (Polynomial k)) p i ℓ n f
  obtain ⟨d₁,h₁,e₁⟩ := actual_native_moving_direction_slope_kernel_open (L := FractionRing (Polynomial k)) p i ℓ (n+1) f
  obtain ⟨d₂,h₂,e₂⟩ := actual_native_moving_direction_slope_kernel_open (L := FractionRing (Polynomial k)) p i ℓ (n+2) f
  let d := d₀*d₁*d₂
  have hd : d ≠ 0 := mul_ne_zero (mul_ne_zero h₀ h₁) h₂
  have hne : ∃ t : k, d.eval t ≠ 0 := by
    by_contra! h
    apply hd
    apply Polynomial.funext
    intro t
    rw [h t,Polynomial.eval_zero]
  refine ⟨d,hd,hne,fun t ht => ?_⟩
  have hprod : d₀.eval t*d₁.eval t*d₂.eval t ≠ 0 := by
    simpa only [d,Polynomial.eval_mul] using ht
  rw [e₀ t (left_ne_zero_of_mul (left_ne_zero_of_mul hprod)),
      e₁ t (right_ne_zero_of_mul (left_ne_zero_of_mul hprod)),
      e₂ t (right_ne_zero_of_mul hprod)]
  exact actual_generic_native_moving_direction_discrete_convex (L := FractionRing (Polynomial k)) p i ℓ n f hOrder
end
end BiranII.NativeOriginalMovingDirectionRankOpen
