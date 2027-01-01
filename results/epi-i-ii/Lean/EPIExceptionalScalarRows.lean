import EPIExceptionalAxisDegree

/-! The exact local row count per symbol coefficient. No assumption
that the tangent cone has distinct roots is needed. -/
namespace EPI.Incidence.Coble.TwoWeights.Radial
noncomputable section
set_option autoImplicit false
open MvPolynomial
open EPIOneMarkedRees EPI.PolynomialJet EPIShared.ActualAtSitesMatrix
open Image Bridge Smoothing Seam
universe u
variable {K : Type u} [Field K]

open PlaneBlowup
variable {z : K × K} {m : ℕ} {f : Bin K}

variable [Infinite K]

theorem radius_regular_on (h : ExactOrder z f m) (i : Fin 2) :
    IsLeftRegular (res (strict z i m f) (X 0)) := by
  apply isLeftRegular_iff_right_eq_zero_of_mul.mpr
  intro y t
  obtain ⟨g,rfl⟩ := Ideal.Quotient.mk_surjective y
  let H := strict z i m f
  change res H (X 0) * res H g = 0 at t
  rw [← map_mul,res_zero] at t
  exact res_zero.mpr (strict_axis_regular h i 1 g (by rwa [pow_one]))

theorem radius_regular (h : ExactOrder z f m) :
    IsLeftRegular (res (strict z 0 m f) (X 0)) :=
  radius_regular_on h 0

abbrev window (H : Bin K) (n : ℕ) :=
  Coord H ⧸ Ideal.span ({res H (X 0 ^ n)} : Set (Coord H))

def planeRows (h : ExactOrder z f m) (u : IsUnit (constantCoeff (strict z 1 m f))) (n : ℕ) :
    window (strict z 0 m f) n ≃ₗ[K] (Fin n → Fin m → K) := by
  unfold window
  rw [map_pow]
  let hm := axis_degree h.1 u
  let e := expansion _ _ (radius_regular h) (span_axis _ hm) (separate_axis _ hm) n
  exact e.symm.trans (LinearEquiv.piCongrRight (fun _ => Polynomial.degreeLTEquiv K m))

theorem window_size (h : ExactOrder z f m) (u : IsUnit (constantCoeff (strict z 1 m f))) (n : ℕ) :
    Module.finrank K (window (strict z 0 m f) n) = n*m := by
  rw [(planeRows h u n).finrank_eq]
  simp [Module.finrank_pi_fintype]

end
end EPI.Incidence.Coble.TwoWeights.Radial
