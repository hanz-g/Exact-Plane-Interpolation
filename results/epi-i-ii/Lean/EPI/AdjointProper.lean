import EPI.AdjointSingle
import EPI.CriteriaIntersection

/-! Independence in the upper range for proper points over an infinite field. -/
namespace EPI.Adjoint
open BiranII Module LinearMap EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
noncomputable section
set_option autoImplicit false

variable {K : Type*} [Field K] {n k m d r : ℕ} {f g u v : R K}

open EPI.Quartet.Criteria EPI.Endpoint
variable {ι : Type*} [Fintype ι] (p : ι → K × K) (w : ι → ℕ)

def PointNef : Prop := ∀ f : R K, f ≠ 0 → ∀ a : ι → ℕ,
  (∀ i, f ∈ markedIdeal (p i) ^ a i) → product w a ^ 2 ≤ normSq w * f.totalDegree ^ 2

abbrev powers (i : ι) := markedIdeal (p i) ^ w i

theorem point_tests (a : PointNef p (above w)) (t : f ≠ 0) :
    TestsOn p (powers p w) (normSq (above w)) f := by
  choose b i j using fun k => local_power (p k) (w k) t
  exact ⟨fun k => (w k+1)*b k,fun k => b k^2,
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (above w) b,a f t b i,j⟩

omit [Fintype ι] in
theorem plain_sections (d : ℕ) :
    sections (⨅ i, powers p w i) (d+1) = system w p d := by
  ext f
  rw [mem_sections,mem_system,cut,polynomial_range,mem_restrictTotalDegree,Ideal.mem_iInf]

theorem proper_high [Infinite K] (hp : Function.Injective p)
    (a : PointNef p (above w)) (b : normSq (above w) < (d+3)^2) :
    planeDim w p (d+1) + jetLength w = tri (d+1) := by
  have y : ∀ i, AtPoint (p i) (powers p w i) := fun i => ⟨w i,le_rfl⟩
  have h := high p _ hp y b (fun _ => point_tests p w a)
  rw [plain_sections,system_dimension] at h
  simpa only [powers,colength,quotient_length,jetLength] using h

end
end EPI.Adjoint
