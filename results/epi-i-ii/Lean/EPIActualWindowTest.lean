import EPI.SeamExceptionalLineZero
import EPIChartLocalizationTest

/-! The actual open containing a marked exceptional curve detects
the whole fat point to arbitrary order in either radial chart. -/
namespace EPI.Incidence.Coble.Hartogs
open AlgebraicGeometry CategoryTheory Opposite
open EPI.Incidence.Marked hiding X
open ProjectiveMarks RadialChart TwoWeights Bridge ReesChange Smoothing
open MvPolynomial EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
variable {R : Type u} [CommRing R] {W : Ten → Fin 2 → R} {j : Ten}
variable (L : ProjectiveMarks.Window W j) (i : Fin 2)

theorem regular_mask : IsCoprime (X 0) (filterPoly L i) := by
  have h : 1 - filterPoly L i ∈ RingHom.ker (ExceptionalLine.cut R) := by
    rw [RingHom.mem_ker,map_sub,map_one,ExceptionalLine.mask_one,sub_self]
  rw [ExceptionalLine.kernel,Ideal.mem_span_singleton] at h
  obtain ⟨t,ht⟩ := h
  exact ⟨t,1,by rw [one_mul,mul_comm,← ht,sub_add_cancel]⟩

abbrev thick (m : ℕ) : Ideal (RingOf L i) := Ideal.span {radius L i ^ m}

def probe (m : ℕ) : Bin R →+* (RingOf L i ⧸ thick L i m) :=
  (Ideal.Quotient.mk (thick L i m)).comp ((restrictRing L i).comp (radial (W j) i))

theorem probe_iff {z : R × R} (h : W j = markCoordinate z) (m : ℕ) (F : Bin R) :
    probe L i m F = 0 ↔ OnChart z i m F := by
  rw [probe,RingHom.comp_apply,RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem,thick,
    Ideal.mem_span_singleton,h]
  exact chart_localized_iff (RingOf L i) (regular_mask L i) z i F

end
end EPI.Incidence.Coble.Hartogs
