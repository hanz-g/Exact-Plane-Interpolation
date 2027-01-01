import EPI.MarkedMeetGenerate

/-! A section through one ordinary point separates it from every other point, including the exceptional curves and the line at infinity. -/
namespace EPI.Incidence.Coble.MarkedMeet
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup
open EPI.Incidence.Coble.FastSmooth
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module EPI.Leading
open EPI.Incidence.Coble.Torsion
variable {K T : Type*} [Field K] [CommRing T] [Algebra K T]
variable {U V : Submodule K T} {g x r : T}
variable {a b c : Div} {v : Ten → K × K} {f j l m : R K} {z : Fin 2 → K}

theorem separating_line (u : ∀ i, z ≠ markCoordinate (v i))
    (P : Spot v) (h : P ≠ .ordinary z u) :
    ∃ l ∈ sections v plane, eval z l = 0 ∧ value P plane l ≠ 0 := by
  cases P with
  | ordinary x m =>
    have b : x ≠ z := by intro d;subst x;exact h rfl
    obtain ⟨i,t⟩ := Function.ne_iff.mp b
    exact ⟨_,linear_mem i (z i),by simp,by simpa [value] using sub_ne_zero.mpr t⟩
  | infinity x m =>
    obtain ⟨i,t⟩ := m
    refine ⟨_,linear_mem i (z i),by simp,?_⟩
    change eval x (top 1 (X i - C (z i))) ≠ 0
    rw [map_sub,top_coordinate,show top 1 (C (z i) : R K) = 0 from
      homogeneousComponent_eq_zero _ _ (by simp),sub_zero,eval_X]
    exact t
  | above k x _ =>
    obtain ⟨i,t⟩ := Function.ne_iff.mp (u k).symm
    refine ⟨_,linear_mem i (z i),by simp,?_⟩
    change eval x (top 0 (shift (v k) (X i - C (z i)))) ≠ 0
    simp only [top,homogeneousComponent_zero,(first_coeff _ _ 0).1,eval_C]
    simpa using sub_ne_zero.mpr t

theorem separate_high (u : ∀ i, z ≠ markCoordinate (v i))
    (i : Function.Injective v) (b' : Nonnegative b)
    {d : ℕ} (s : (∑ j, b.2 j).toNat ≤ d) (P : Spot v) (h : P ≠ .ordinary z u) :
    ∃ l ∈ sections v (twist b (d+1)), eval z l = 0 ∧ value P (twist b (d+1)) l ≠ 0 := by
  obtain ⟨l,k,t,e⟩ := separating_line u P h
  obtain ⟨r,w,y⟩ := (high_free b' i s).away P
  have p := (Generated.plane v).bounds
  have f : twist b (d+1) = plane + twist b d := by
    ext <;> simp [twist,plane]
    ring
  rw [f]
  exact ⟨l*r,sections_mul p.1 (b'.twisted d).1 k w,by rw [map_mul,t,zero_mul],
    by rw [value_mul P p (b'.twisted d) k w];exact mul_ne_zero e y⟩

end
end EPI.Incidence.Coble.MarkedMeet
