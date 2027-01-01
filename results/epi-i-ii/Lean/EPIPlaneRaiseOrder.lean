import EPITwoDirectionsDivide
import EPI.CuspBinary
import EPI.CobleSpots

/-! Lift one vanishing binary remainder to a plane correction. -/
namespace EPI.Incidence.Coble.TwoWeights.Radial
noncomputable section
set_option autoImplicit false
open MvPolynomial PlaneBlowup EPIShared.ActualAtSitesMatrix EPIOneMarkedRees
open Image Bridge Smoothing Seam EPI.PolynomialJet EPI.Leading
universe u
variable {K : Type u} [Field K] {m n : ℕ} {z : K × K} {f g : Bin K}

local notation "tr" => EPI.PolynomialJet.shift

theorem one_higher (e : g ∈ markedIdeal z ^ n) (h : top n (tr z g) = 0) :
    g ∈ markedIdeal z ^ (n+1) := by
  by_contra t
  exact (show ExactOrder z g n from ⟨e,t⟩).initial h

theorem improve (h : ExactOrder z f m) (e : g ∈ markedIdeal z ^ n)
    (w : top m (tr z f) ∣ top n (tr z g)) :
    ∃ q, g - f * q ∈ markedIdeal z ^ (n+1) := by
  by_cases l : top n (tr z g) = 0
  · exact ⟨0,by rw [mul_zero,sub_zero];exact one_higher e l⟩
  obtain ⟨b,d⟩ := w
  have hb : b ≠ 0 := by rintro rfl;rw [mul_zero] at d; exact l d
  have u : (top m (tr z f)).IsHomogeneous m := homogeneousComponent_isHomogeneous _ _
  have v : (top n (tr z g)).IsHomogeneous n := homogeneousComponent_isHomogeneous _ _
  have k := v.totalDegree_le
  rw [d,totalDegree_mul_of_isDomain h.initial hb,u.totalDegree h.initial] at k
  have t : m + (n-m) = n := by omega
  have a : b.IsHomogeneous (n-m) := Cusp.homogeneous_quotient u h.initial (by rwa [t,← d])
  let q := (tr z).symm b
  have hq : tr z q = b := (tr z).apply_symm_apply _
  have p : q ∈ markedIdeal z ^ (n-m) := by
    rw [marked_iff,hq]
    intro i j ij
    exact a.coeff_eq_zero (by rw [index_degree];omega)
  have fg : f*q ∈ markedIdeal z ^ n := by
    have y := Ideal.mul_mem_mul h.1 p
    rwa [← pow_add,t] at y
  refine ⟨q,one_higher (Ideal.sub_mem _ e fg) ?_⟩
  have b' := initial_mul h.1 p
  rw [t,hq,homogeneousComponent_eq_self a,← d] at b'
  rw [map_sub,map_sub,b',sub_self]

end
end EPI.Incidence.Coble.TwoWeights.Radial
