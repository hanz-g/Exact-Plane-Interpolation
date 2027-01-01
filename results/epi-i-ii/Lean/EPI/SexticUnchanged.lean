import EPI.SexticPair

/-! Neither relaxation enlarges the sextic kernel, even if used together.
First restore order four at B, and only then restore order five at A. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

open EPI.Leading EPI.Collision LinearMap EPI.Plane EPIShared.ActualAtSitesMatrix
namespace Sextic
variable {p q r : K × K} {i j n : ℕ}

variable [CharZero K]

theorem unchanged (h : f.totalDegree ≤ 6)
    (a : f ∈ markedIdeal (A K) ^ 4) (b : f ∈ markedIdeal (B K) ^ 3)
    (u : three K false ∣ top 4 (shift (A K) f))
    (w : three K true ∣ top 3 (shift (B K) f)) :
    f ∈ markedIdeal (A K) ^ 5 ∧ f ∈ markedIdeal (B K) ^ 4 := by
  have e : eqn (A K) (B K) ^ 1 ∣ f := by
    rw [pow_one]
    exact PlaneLine.forced (neq (area_first K)) a b (by omega)
  have r : f ∈ markedIdeal (B K) ^ 4 :=
    strengthen rfl b e w (nonparallel K true) (degree_three K true) (by decide)
  obtain ⟨g,l,_⟩ := peel (i:=2) (j:=2) (n:=4) (area_first K) (by decide) 2 h a r
  have t : eqn (A K) (B K) ^ 2 ∣ f := ⟨g,l⟩
  exact ⟨strengthen rfl a t u (nonparallel K false) (degree_three K false) (by decide),r⟩

end Sextic

end
end EPI.Quartet
