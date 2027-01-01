import EPI.CobleRich

/-! The restricted sextic is a square in the function field of every candidate prime root. Construct the numerator and denominator with common interpolation zeros. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {a b : Div}

open Module
variable {f j : R K} {z : Div} {n : ℕ}

theorem shifted_pos {b : Div} (d : 3 ≤ b.1) : 0 ≤ (b+canonical).1 := by
  change 0 ≤ b.1 + -3
  omega

theorem cancel_twists (b : Div) : J + ((b+canonical)+(b+canonical)) = b+b := by
  rw [marked_J]
  module

theorem Window.ratio [IsAlgClosed K] (h : Window v a z f b n) (p : Prime f)
    (s : j ∈ sections v J) :
    ∃ E : Fin n → Coord f →ₐ[K] K, Onto E (W v f (b+canonical+z)) ∧
    ∃ q ∈ W v f (b+canonical), q ≠ 0 ∧ ∃ w ∈ W v f b,
      res f j * q^2 = w^2 ∧ (∀ i, E i q = 0) ∧ ∀ i, E i w = 0 := by
  let := in_domain p
  have d := h.degree
  have l := shifted_pos d
  have t : 0 ≤ b.1 := by omega
  obtain ⟨E,u,e,o⟩ := (rich p (by omega : 1 ≤ b.1) h.lower).select (n:=n)
    (V:=W v f (b+canonical+z)) (by rw [h.dimension];omega) (by rw [h.sum];omega)
  obtain ⟨x,g,c,r⟩ := vanish E (U:=W v f b) (by rw [h.dimension];omega)
  have A : PencilData E (W v f b) (W v f (b+b)) x :=
    ⟨h.dimension,h.twice,u,o,fun _ h _ k => restriction_mul t t h k,g,c,r⟩
  obtain ⟨q,y,m,i⟩ := vanish E (U:=W v f (b+canonical)) (by rw [h.shifted];omega)
  have j₀ : res f j ∈ W v f J := mem_W.mpr ⟨j,s,rfl⟩
  have j₁ : res f j * q^2 ∈ W v f (b+b) := by
    have l₁ := restriction_mul (show 0 ≤ J.1 by decide)
      (show 0 ≤ (b+canonical+(b+canonical)).1 by rw [Prod.fst_add];omega)
      j₀ (restriction_mul l l y y)
    rwa [cancel_twists,← pow_two] at l₁
  obtain ⟨w,y',t',o'⟩ := A.square j₁ i
  exact ⟨E,e,q,y,m,w,y',t',i,o'⟩

end
end EPI.Incidence.Coble
