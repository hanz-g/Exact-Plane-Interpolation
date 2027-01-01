import EPIPlaneRaiseOrder
import EPIExceptionalScalarRows

/-! Contract the two strict-chart conditions on a plane polynomial
to membership in (f) + m_z^n, at every order n. -/
namespace EPI.Incidence.Coble.TwoWeights.Radial
noncomputable section
set_option autoImplicit false
open MvPolynomial PlaneBlowup EPIShared.ActualAtSitesMatrix EPIOneMarkedRees
open Image Bridge Smoothing Seam EPI.PolynomialJet EPI.Leading
universe u
variable {K : Type u} [Field K] {m n : ℕ} {z : K × K} {f g : Bin K}

def passes (z : K × K) (m : ℕ) (f : Bin K) (n : ℕ) (g : Bin K) : Prop :=
  ∀ i, res (strict z i m f) (X 0)^n ∣ res _ (blow z i g)

theorem passes_sub (h : ExactOrder z f m) (q : Bin K) :
    passes z m f n (g - f*q) ↔ passes z m f n g := by
  apply forall_congr'
  intro i
  have e : res (strict z i m f) (strict z i m f) = 0 := res_zero.mpr dvd_rfl
  rw [map_sub,map_mul,strict_factor i h.1,map_sub,map_mul,map_mul,e,mul_zero,zero_mul,sub_zero]

theorem of_marked (h : g ∈ markedIdeal z ^ n) : passes z m f n g := by
  intro i
  rw [strict_factor i h,map_mul,map_pow]
  exact dvd_mul_right _ _

variable [Infinite K]

theorem direction_dvd (h : ExactOrder z f m) (e : g ∈ markedIdeal z ^ n)
    (t : passes z m f (n+1) g) (i : Fin 2) :
    onAxis K (strict z i m f) ∣ onAxis K (strict z i n g) := by
  have q := t i
  rw [strict_factor i e,map_mul,map_pow,pow_succ,((radius_regular_on h i).pow n).dvd_cancel_left] at q
  exact (axis_dvd _ _).mp q

theorem contract (h : ExactOrder z f m) :
    passes z m f n g ↔ ∃ q, g - f*q ∈ markedIdeal z ^ n := by
  constructor
  · intro t
    induction n with
    | zero => exact ⟨0,by simp⟩
    | succ n ih =>
      obtain ⟨q,e⟩ := ih (fun i => dvd_trans (pow_dvd_pow _ (Nat.le_succ _)) (t i))
      have b := (passes_sub h q).mpr t
      have r := binary_dvd h.1 e (direction_dvd h e b)
      obtain ⟨u,j⟩ := improve h e r
      exact ⟨q+u,by rwa [mul_add,← sub_sub]⟩
  · rintro ⟨q,e⟩
    exact (passes_sub h q).mp (of_marked e)

end
end EPI.Incidence.Coble.TwoWeights.Radial
