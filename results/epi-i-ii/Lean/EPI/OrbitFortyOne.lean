import EPI.OrbitCertificate
import BiranIIRenamePlane

/-! Two orbits of length five over the field of order 41. -/
namespace EPI.Orbit.FortyOne
open BiranII EPIShared.ActualAtSitesMatrix EPI.Hasse
noncomputable section
set_option autoImplicit false
local instance : Fact (Nat.Prime 41) := ⟨by decide⟩

def reps : Sites := fun i => if i = 0 then (1,1) else (2,9)
def roots : Fin 5 → ZMod 41 := ![1,10,16,18,37]

theorem roots_inj : Function.Injective roots := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

theorem roots_pow (i : Fin 5) : roots i ^ 5 = 1 := by
  fin_cases i <;> decide

abbrev positions := atIntegers (ZMod 41) (marks 2 reps)
abbrev orbit := sites 2 positions roots
abbrev Test (m d k n : ℕ) := Block (actual (fun _ => m) positions d) (weight 2) 5 k n

theorem checked {m d b₀ b₁ b₂ b₃ b₄ : ℕ}
    (h₀ : Test m d 0 b₀) (h₁ : Test m d 1 b₁) (h₂ : Test m d 2 b₂)
    (h₃ : Test m d 3 b₃) (h₄ : Test m d 4 b₄)
    (hs : min (tri d) (10 * tri m) ≤ b₀+b₁+b₂+b₃+b₄) :
    planeExact (fun _ => m) orbit d := by
  let b : Fin 5 → ℕ := ![b₀,b₁,b₂,b₃,b₄]
  have h (i : Fin 5) : Test m d i.val (b i) := by
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄
  apply scaled_exact 2 (fun _ : Fin 2 => m) positions d roots roots_inj roots_pow b h
  have he : jetLength (mult 5 (fun _ : Fin 2 => m)) = 10 * tri m := by
    simp [jetLength,mult]
  rw [he]
  simpa [b,Fin.sum_univ_succ,add_assoc] using hs

def integerOrbit (i : Fin 10) : ℤ × ℤ :=
  let p := orbit ((@finProdFinEquiv 5 2).symm i)
  (p.1.val,p.2.val)

theorem reduction :
    atIntegers (ZMod 41) integerOrbit = orbit ∘ (@finProdFinEquiv 5 2).symm := by
  funext i
  simp [integerOrbit,atIntegers]

theorem transfer {m d : ℕ} (h : planeExact (fun _ => m) orbit d) :
    planeExact (fun _ => m) (atIntegers (ZMod 41) integerOrbit) d := by
  rw [reduction]
  let e : Fin 10 ≃ Fin 5 × Fin 2 := (@finProdFinEquiv 5 2).symm
  change planeExact ((fun _ : Fin 5 × Fin 2 => m) ∘ e) (orbit ∘ e) d
  rw [planeExact,planeDim,rename_ker,rename_length]
  exact h

theorem adjacent {m k : ℕ} (h : critical (10 * tri m) k)
    (lo : planeExact (fun _ => m) orbit k) (up : planeExact (fun _ => m) orbit (k+1))
    (d : ℕ) : planeExact (fun _ => m) (atIntegers (ZMod 41) integerOrbit) d := by
  have hk : critical (jetLength (fun _ : Fin 10 => m)) k := by
    simpa only [uniform_length] using h
  exact (all_cutoffs_iff hk).mpr ⟨transfer lo,fun _ => transfer up⟩ d

end
end EPI.Orbit.FortyOne
