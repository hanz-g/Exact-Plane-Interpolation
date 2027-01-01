import EPI.SexticJoinRank

/-! The joining line is the second variable. Too many distinct
required linear factors force a binary row to vanish. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

open EPI.Leading EPI.Collision LinearMap EPI.Plane EPIShared.ActualAtSitesMatrix
namespace Sextic
variable {p q r : K × K} {i j n : ℕ}

theorem raise (h : f ∈ markedIdeal p ^ n) (e : top n (shift p f) = 0) :
    f ∈ markedIdeal p ^ (n+1) := by
  rw [marked_iff] at h ⊢
  intro x y b
  by_cases a : x+y < n
  · exact h x y a
  have t : x+y = n := by omega
  have u := congrArg (fun v : R K => v.coeff (index x y)) e
  simpa [top,coeff_homogeneousComponent,t] using u

theorem join (K : Type*) [Field K] : eqn (A K) (B K) = X 1 := by simp [eqn,A,B]

theorem join_shift (a : p.2 = 0) (n : ℕ) (h : eqn (A K) (B K) ^ n ∣ f) :
    X 1 ^ n ∣ shift p f := by
  have z : markCoordinate p 1 = 0 := a
  have e := map_dvd (shift p) h
  rwa [join,map_pow,shift_X,z,map_zero,add_zero] at e

theorem obstacle (a : X 1 ^ i ∣ f) (b : g ∣ f) (v : ¬ X 1 ∣ g) (e : g.totalDegree = j)
    (h : f.totalDegree ≤ n) (l : n < j+i) : f = 0 := by
  obtain ⟨w,rfl⟩ := b
  obtain ⟨z,rfl⟩ := prime_X.pow_dvd_of_dvd_mul_left i v a
  by_contra hc
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hc) (right_ne_zero_of_mul hc),
    e,totalDegree_mul_of_isDomain (left_ne_zero_of_mul (right_ne_zero_of_mul hc))
      (right_ne_zero_of_mul (right_ne_zero_of_mul hc)),totalDegree_X_pow] at h
  omega

theorem top_dvd {g : R K} (u : g.IsHomogeneous i) (v : g ∣ f) (j : ℕ) :
    g ∣ top j f := by
  obtain ⟨r,rfl⟩ := v
  induction r using MvPolynomial.induction_on' with
  | add a b ha hb =>
    rw [mul_add,top,map_add]
    exact dvd_add ha hb
  | monomial d c =>
    rw [top,homogeneousComponent_of_mem (u.mul (isHomogeneous_monomial c rfl))]
    split
    · exact dvd_mul_right _ _
    · exact dvd_zero _

theorem strengthen (a : p.2 = 0) (h : f ∈ markedIdeal p ^ n)
    (e : eqn (A K) (B K) ^ i ∣ f) (b : g ∣ top n (shift p f))
    (v : ¬ X 1 ∣ g) (d : g.totalDegree = j) (l : n < j+i) :
    f ∈ markedIdeal p ^ (n+1) := by
  apply raise h
  apply obstacle (top_dvd (isHomogeneous_X_pow _ i) (join_shift a i e) n) b v d _ l
  by_cases z : top n (shift p f) = 0
  · simp [z]
  exact ((homogeneousComponent_isHomogeneous n _).totalDegree z).le

end Sextic

end
end EPI.Quartet
