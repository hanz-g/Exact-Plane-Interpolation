import EPI.FreeRectangle

/-! Finite verification interface for the first degree above the strip. -/
namespace EPI.Roster.Upper
open EPI.Sextic.Sample EPI.Roster.Rect EPI.Roster.Transform Polynomial
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
open Matrix Module LinearMap

open EPIShared.ActualAtSitesMatrix BiranII EPI.Sextic EPI.Roster.Five

def First (d m : ℕ) := (d+2)^2 ≤ 10*(m+1)^2 ∧ 10*(m+1)^2 < (d+3)^2

theorem First.unique {d e m : ℕ} (h : First d m) (g : First e m) : d = e := by
  rcases lt_trichotomy d e with l|l|l
  · exact False.elim (h.2.not_ge ((Nat.pow_le_pow_left (by omega : d+3 ≤ e+2) 2).trans g.1))
  · exact l
  exact False.elim (g.2.not_ge ((Nat.pow_le_pow_left (by omega : e+3 ≤ d+2) 2).trans h.1))

def At (m : ℕ) := ∀ d : ℕ, First d m →
  genericDim (fun _ : Fin 10 => m) (d+1) ≤ (χ d m).toNat

def Checked (ms : List ℕ) := ∀ m ∈ ms, At m

theorem Checked.cons {m : ℕ} {ms : List ℕ} (h : At m) (g : Checked ms) :
    Checked (m::ms) := by
  intro j hj
  rcases List.mem_cons.mp hj with rfl|b
  · exact h
  exact g _ b

theorem Checked.nil : Checked [] := fun _ h => False.elim (List.not_mem_nil h)

theorem Checked.append {ms ns : List ℕ} (h : Checked ms) (g : Checked ns) :
    Checked (ms++ns) := by
  intro j hj
  exact (List.mem_append.mp hj).elim (h _) (g _)

theorem at_of_bound {d m : ℕ} (f : First d m)
    (g : genericDim (fun _ : Fin 10 => m) (d+1) ≤ (χ d m).toNat) : At m := by
  intro e h
  rw [h.unique f]
  exact g

theorem pass {d m H P T w L n₀ n₁ n₂ n₃ n₄ : ℕ} {U : ℤ}
    (f : First d m) (a : Parameters d m H P T w U)
    (g : (H+1)*(P+1) - (n₀+n₁+n₂+n₃+n₄) ≤ (χ d m).toNat)
    (b₀ : Minor H P U L w 0 n₀) (b₁ : Minor H P U L w 1 n₁)
    (b₂ : Minor H P U L w 2 n₂) (b₃ : Minor H P U L w 3 n₃)
    (b₄ : Minor H P U L w 4 n₄) : At m :=
  at_of_bound f (free_pass a g b₀ b₁ b₂ b₃ b₄)

end
end EPI.Roster.Upper
