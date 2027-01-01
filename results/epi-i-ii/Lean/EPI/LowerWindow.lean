import EPI.StrictWeights
import EPI.FreeRectangle

/-! Pell coordinates for the homogeneous degree just below the open strip.
A finite list of residual pairs suffices for an entire lower region. -/
namespace EPI.Roster.Five
open EPI.Sextic EPI.Sextic.Sample EPI.Roster.Rect Matrix Module LinearMap
noncomputable section
set_option autoImplicit false
local instance : Fact (Nat.Prime 1021) := ⟨prime⟩

open EPIShared.ActualAtSitesMatrix BiranII
namespace Below

def vanish (r x : ℕ) : Prop :=
  genericDim (fun _ : Fin 10 => 228*r+721*x) (721*r+2280*x+1) = 0

def Verified (rs : List (ℕ × ℕ)) :=
  ∀ y ∈ rs, vanish y.1 y.2

theorem Verified.cons {r x : ℕ} {rs : List (ℕ × ℕ)} (a : vanish r x)
    (b : Verified rs) : Verified ((r,x)::rs) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl|m
  · exact a
  exact b y m

theorem Verified.append {rs ts : List (ℕ × ℕ)} (a : Verified rs) (b : Verified ts) :
    Verified (rs ++ ts) := by
  intro y hy
  exact (List.mem_append.mp hy).elim (a y) (b y)

theorem Verified.nil : Verified [] := fun _ h => False.elim (List.not_mem_nil h)

def covers (M R X : ℕ) (rs : List (ℕ × ℕ)) :=
  (List.range R).all fun r => (List.range X).all fun x =>
    decide (r = 0 ∨ M < 228*r+721*x ∨ 10*x^2 ≤ r^2) || rs.contains (r,x)

def Complete (M : ℕ) : Prop :=
  ∀ d m : ℕ, m ≤ M → d^2 < 10*m^2 → genericDim (fun _ : Fin 10 => m) (d+1) = 0

theorem residual {d m : ℕ} (h : d^2 < 10*m^2) (g : 2280*m < 721*d) :
    ∃ r x : ℕ, 0 < r ∧ m = 228*r+721*x ∧ d = 721*r+2280*x ∧ r^2 < 10*x^2 := by
  have p : 228*d ≤ 721*m := by
    by_contra! e
    have b := Nat.pow_le_pow_left e.le 2
    nlinarith
  let r := 721*d-2280*m
  let x := 721*m-228*d
  have a : m = 228*r+721*x := by omega
  have b : d = 721*r+2280*x := by omega
  refine ⟨r,x,by omega,a,b,?_⟩
  rw [a,b] at h
  nlinarith

theorem complete {M R X : ℕ} {rs : List (ℕ × ℕ)} (b : Verified rs)
    (u : M < 721*X) (v : 10*(X-1)^2 ≤ R^2) (c : covers M R X rs = true) :
    Complete M := by
  intro d m hm h
  rcases le_or_gt (721*d) (2280*m) with l|g
  · exact Edge.closed_dimension (by intro e;simp [e] at h) l
  obtain ⟨r,x,hr,a,f,k⟩ := residual h g
  have hx : x < X := by omega
  have hl : r < R := by
    by_contra! e
    exact k.not_ge ((Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left (show x ≤ X-1 by omega) 2)).trans
      (v.trans (Nat.pow_le_pow_left e 2)))
  have t := List.all_eq_true.mp (List.all_eq_true.mp c r (List.mem_range.mpr hl))
    x (List.mem_range.mpr hx)
  rcases Bool.or_eq_true_iff.mp t with y|y
  · have := of_decide_eq_true y
    omega
  rw [a,f]
  exact b (r,x) (List.contains_iff_mem.mp y)

end Below

end
end EPI.Roster.Five
