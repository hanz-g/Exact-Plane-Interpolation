import EPI.CuspJetTrace

/-! When the prescribed contacts exhaust the entire pullback degree, the two leading jets agree after the explicit endpoint and finite-branch scalings. -/
namespace EPI.Incidence.Coble.Cusp
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {f : R K} {x : Point K}

open Image
variable {F : H 3 K}

variable {p : K × K} {d m n : ℕ}

open EPI.Leading
variable {r : ℕ}

def atStart (g : R K) := eval ![16,1] g
def atEnd (x : Point K) (g : R K) := eval ![x 4,0] g

theorem trace_start (x : Point K) (t : f ∈ markedIdeal (0,0) ^ m) (d : ℕ) :
    eval ![0,1] (jetTrace x d m f) = (x 0)^(d-m) * atStart (top m f) := by
  rw [trace_at x _ (by simp [axis]) t d,v_start]
  simp [U,Image.W,atStart,map_ofNat]

theorem trace_end (x : Point K) (t : f ∈ markedIdeal (0,0) ^ m) (d : ℕ) :
    eval ![1,0] (jetTrace x d m f) = atEnd x (top m f) := by
  rw [trace_at x _ (by simp [axis]) t d,v_end]
  simp [U,Image.W,atEnd,map_ofNat]

theorem form_of_mem (t : f ∈ sections v (systemClass d m n)) :
    ∃ F : H 3 K, F.IsHomogeneous d ∧ affine F = f :=
  lift_form (by simpa only [systemClass,Int.toNat_natCast] using (mem_sections.mp t).1)

theorem at_origin (t : f ∈ sections (site x) (systemClass d m n)) :
    f ∈ markedIdeal (0,0) ^ m := by
  rw [← first_site x]
  exact first_order t

theorem exhausted (e : FieldOfDefinition →+* K)
    (t : f ∈ sections (site (point e)) (systemClass d m n)) (l : 6*d = 2*m+18*n) :
    (point e 0)^(d-m) * atStart (top m f) =
    pairs (point e)^n * atEnd (point e) (top m f) := by
  obtain ⟨F,h,rfl⟩ := form_of_mem t
  obtain ⟨q,b,z⟩ := residual_binary e h t (r:=0) (by omega)
  have y := at_origin t
  rw [trace_formula h y,mul_assoc (axis K ^ m),constant b] at z
  have s := mul_left_cancel₀ (pow_ne_zero _ (axis_nonzero K)) z
  rw [← trace_start (point e) y,← trace_end (point e) y d,s,map_mul,map_mul,map_pow,
    map_pow,(endpoints_finite _).1,(endpoints_finite _).2,eval_C,eval_C,one_pow,one_mul]

theorem neighbour_gap (e : FieldOfDefinition →+* K)
    (t : f ∈ sections (site (point e)) neighbour) (a : f ≠ 0) :
    (point e 0)^4 * atStart (top 8 f) ≠
    factor (point e) * atEnd (point e) (top 8 f) := by
  change f ∈ sections _ (systemClass 12 8 3) at t
  obtain ⟨F,h,rfl⟩ := form_of_mem t
  have y := at_origin t
  have z := (pull_remainder h t).symm.trans (trace_formula h y (point e))
  have k := mul_left_cancel₀ (pow_ne_zero 8 (axis_nonzero K)) z
  have r := discrepancy_ne e t a
  rw [discrepancy,k,trace_start _ y,trace_end _ y] at r
  exact sub_ne_zero.mp r

end
end EPI.Incidence.Coble.Cusp
