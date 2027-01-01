import EPIPaperISexticOriginalCobleOppositeLeadingGraphScalars
import EPICoblePolynomialBranchLeadingRemainders
import EPIPaperICobleWBranchSeries

/-! Actual original (13.5) rows S₀,S₁ on the literal branch substitution. The O(w³) terms are
exact divisible remainders. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open Polynomial EPIPaperI.CobleWBranchSeries
open EPI.CoblePolynomialBranchLeadingRemainders
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev a (i : ActualE0BranchIndex) := originalCobleEulerAllBranchParameter K i
private abbrev P := originalCobleEulerAllBranchPolynomial K
private abbrev A := originalCobleOppositeEven K
private abbrev B := originalCobleOppositeOdd K
private abbrev f := pointConst K
private abbrev w := branchParameter K
private abbrev θ := branchTheta K

def originalCobleOppositeBranchS0 (i : ActualE0BranchIndex) : BranchSeries K :=
  (A K).eval₂ (f K) (branchZ K (a K i)) +
    branchY K (a K i)*(B K).eval₂ (f K) (branchZ K (a K i))
def originalCobleOppositeBranchS1 (i : ActualE0BranchIndex) : BranchSeries K :=
  branchZ K (a K i)*(B K).eval₂ (f K) (branchZ K (a K i)) +
    branchY K (a K i)*(A K).eval₂ (f K) (branchZ K (a K i))

theorem original_coble_opposite_branch_series_leading_rows (i : ActualE0BranchIndex) :
    let p := (P K).derivative.eval (a K i)
    let c := originalCobleOppositeLeadingGraphC K i
    (∃ r : BranchSeries K, originalCobleOppositeBranchS0 K i =
      (w K)^2*(f K (p^2))*(1+(f K c)*θ K)+(w K)^3*r) ∧
    (∃ r : BranchSeries K, originalCobleOppositeBranchS1 K i =
      (w K)^2*(f K (a K i*p^2))*(1-(f K c)*θ K)+(w K)^3*r) := by
  let x := a K i
  let y := branchY K x
  let z := branchZ K x
  let W := w K
  let T := θ K
  let p := (P K).derivative.eval x
  let c := originalCobleOppositeLeadingGraphC K i
  let α := (A K).derivative.eval (x^2)
  let β := (B K).derivative.eval (x^2)
  let b := (B K).eval (x^2)
  let A₀ := (A K).eval₂ (f K) (y^2)
  let B₀ := (B K).eval₂ (f K) (y^2)
  obtain ⟨r,hr⟩ := root_eval₂_square_leading (f K) (P K) x
    (original_Coble_branch_P20_eval_zero K i) W
  have hP : A₀ + y*B₀ = W^2*(f K p)^2 + W^3*r := by
    have h := congrArg (fun Q : Polynomial K => Q.eval₂ (f K) y)
      (original_Coble_even_odd_polynomial_identity K)
    simp only [Polynomial.eval₂_pow,Polynomial.eval₂_add,Polynomial.eval₂_comp,
      Polynomial.eval₂_mul,Polynomial.eval₂_X] at h
    exact h.symm.trans hr
  obtain ⟨rA,hA⟩ := graph_shift_eval₂_first_order (f K) (A K) x W T
  obtain ⟨rB,hB⟩ := graph_shift_eval₂_first_order (f K) (B K) x W T
  change (A K).eval₂ (f K) z = A₀+W^2*T*(f K α)+W^3*rA at hA
  change (B K).eval₂ (f K) z = B₀+W^2*T*(f K β)+W^3*rB at hB
  have hy : y = f K x + W := rfl
  have hz : z = y^2+T*W^2 := rfl
  have hyy : y^2 = f K (x^2)+W*(2*f K x+W) := by
    rw [hy,map_pow]
    ring
  obtain ⟨r₀,h₀⟩ := eval₂_at_linear_displacement (f K) (B K) (x^2) W (2*f K x+W)
  rw [← hyy] at h₀
  change B₀ = f K b+W*r₀ at h₀
  obtain ⟨hD,hD'⟩ := original_Coble_opposite_graph_leading_derivative_factors K i
  change α+x*β = p^2*c at hD
  change x*(α+x*β)+b = -x*(p^2*c) at hD'
  have hDmap : f K α+f K x*f K β = (f K p)^2*f K c := by
    simpa only [map_add,map_mul,map_pow] using congrArg (f K) hD
  have hDmap' : f K x*(f K α+f K x*f K β)+f K b =
      -f K x*((f K p)^2*f K c) := by
    simpa only [map_add,map_mul,map_pow,map_neg] using congrArg (f K) hD'
  have hS0 :
      originalCobleOppositeBranchS0 K i =
        W^2*(f K p)^2*(1+(f K c)*T)+W^3*(r+rA+y*rB+T*f K β) := by
    change (A K).eval₂ (f K) z+y*(B K).eval₂ (f K) z = _
    rw [hA,hB]
    calc
      _ = (A₀+y*B₀)+W^2*T*(f K α+f K x*f K β)+W^3*(rA+y*rB+T*f K β) := by rw [hy]; ring
      _ = _ := by rw [hP,hDmap]; ring
  have hS1 :
      originalCobleOppositeBranchS1 K i =
        W^2*(f K x)*(f K p)^2*(1-(f K c)*T)+W^3*
          (y*r+(f K p)^2+y*rA+z*rB+T*r₀+
            T*((2*f K x+W)*f K β+f K α+W*T*f K β)) := by
    change z*(B K).eval₂ (f K) z+y*(A K).eval₂ (f K) z = _
    rw [hA,hB]
    calc
      _ = y*(A₀+y*B₀)+W^2*T*(f K x*(f K α+f K x*f K β)+f K b)+W^3*
          (y*rA+z*rB+T*r₀+T*((2*f K x+W)*f K β+f K α+W*T*f K β)) := by
        rw [hz,hy,h₀]
        ring
      _ = _ := by rw [hP,hDmap',hy]; ring
  change (∃ r' : BranchSeries K, originalCobleOppositeBranchS0 K i =
    W^2*(f K (p^2))*(1+(f K c)*T)+W^3*r') ∧
    (∃ r' : BranchSeries K, originalCobleOppositeBranchS1 K i =
      W^2*(f K (x*p^2))*(1-(f K c)*T)+W^3*r')
  constructor
  · refine ⟨r+rA+y*rB+T*f K β,?_⟩
    rw [map_pow]
    exact hS0
  · refine ⟨y*r+(f K p)^2+y*rA+z*rB+T*r₀+
      T*((2*f K x+W)*f K β+f K α+W*T*f K β),?_⟩
    rw [map_mul,map_pow,← mul_assoc (W^2) (f K x) ((f K p)^2)]
    exact hS1

end EPIPaperISexticProj.E0AlgebraicSpecialization
