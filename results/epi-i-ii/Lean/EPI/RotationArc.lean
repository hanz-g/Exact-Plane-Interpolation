import EPI.RotationTrim

/-! For a step between 0.399 and 0.463, a half circle misses one term of each triple. Shorter arcs than the step miss one of every pair. -/

namespace EPI.Moment.Rotation
noncomputable section
set_option autoImplicit false
open Finset

def arc (c w : ℝ) (i : ℤ) := Int.fract (c+w*i)

variable {c w t : ℝ} {i j : ℤ} {s : Finset ℤ} {h : ℤ}

theorem arc_step (g : 0.399 ≤ w) (v : w ≤ 0.463)
    (x : arc c w i ≤ 1/2) (y : arc c w (i+1) ≤ 1/2) :
    arc c w (i+1) = arc c w i+w := by
  let a := ⌊c+w*i⌋
  let b := ⌊c+w*(↑(i+1:ℤ):ℝ)⌋
  have d : arc c w (i+1) = arc c w i + w - ((b-a:ℤ):ℝ) := by
    unfold arc Int.fract a b
    push_cast
    ring
  have p : 0 ≤ arc c w i := Int.fract_nonneg _
  have q : 0 ≤ arc c w (i+1) := Int.fract_nonneg _
  have k : (-1:ℝ) < ((b-a:ℤ):ℝ) ∧ ((b-a:ℤ):ℝ) < 1 := by constructor <;> linarith
  have e : -1 < b-a ∧ b-a < 1 := by exact_mod_cast k
  rw [show b-a=0 by omega,Int.cast_zero,sub_zero] at d
  exact d

theorem pair (g : 0.399 ≤ w) (v : w ≤ 0.463) (e : t < w)
    (f : ∀ i ∈ s, h ≤ i → arc c w i ≤ t) : Holes s h 2 := by
  intro i a
  by_cases b : i ∈ s
  · refine ⟨i+1,by omega,by omega,?_⟩
    intro d
    have x := f i b a
    have y := f _ d (by omega)
    have z := arc_step g v (i:=i) (c:=c) (by linarith) (by linarith)
    have p : 0 ≤ arc c w i := Int.fract_nonneg _
    linarith
  exact ⟨i,by omega,by omega,b⟩

theorem triple (g : 0.399 ≤ w) (v : w ≤ 0.463) (e : t ≤ 1/2)
    (f : ∀ i ∈ s, h ≤ i → arc c w i ≤ t) : Holes s h 3 := by
  intro i a
  by_contra! b
  have z (j : ℤ) (u : i ≤ j) (l : j < i+3) :=
    (f j (b j u l) (a.trans u)).trans e
  have p := z i le_rfl (by omega)
  have q := z (i+1) (by omega) (by omega)
  have r := z (i+1+1) (by omega) (by omega)
  have := arc_step g v p q
  have := arc_step g v q r
  have : 0 ≤ arc c w i := Int.fract_nonneg _
  linarith

end
end EPI.Moment.Rotation
