import EPI.CobleDisjoint

/-! A complete two-dimensional space with an explicit independent pair of sections and no common point on any chart of the blow-up. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {a b : Div}

variable {f g : R K} {z : Div}

open EPI.Leading Module

open EPI.Incidence.Coble.Torsion
variable {d : ℕ}

structure FreePencil (v : Ten → K × K) (a : Div) (s t : R K) : Prop where
  first : s ∈ sections v a
  second : t ∈ sections v a
  independent : LinearIndependent K ![t,s]
  complete : sections v a = Submodule.span K {s,t}
  free : ∀ P : Spot v, value P a s ≠ 0 ∨ value P a t ≠ 0

theorem FreePencil.generated (h : FreePencil v a f g) (m : Nonnegative a) :
    Generated v a := by
  refine ⟨m,fun P => ?_⟩
  rcases h.free P with e|e
  · exact ⟨f,h.first,e⟩
  exact ⟨g,h.second,e⟩

theorem FreePencil.represent (h : FreePencil v a f g) {r : R K} (l : r ∈ sections v a) :
    ∃ x y : K, x • f + y • g = r := by
  rwa [h.complete,Submodule.mem_span_pair] at l

theorem Actual.pencil (u : Actual v a f) (i : Function.Injective v) (p : Prime f)
    (n : Null a) (l : g ∈ sections v (a+a)) (e : ¬f ∣ g) (s : h0 v (a+a) = 2) :
    FreePencil v (a+a) (f*f) g := by
  have m := (u.mul u).mem
  have r : LinearIndependent K ![g,f*f] := by
    rw [linearIndependent_fin2]
    refine ⟨mul_ne_zero u.nz u.nz,fun c w => e ?_⟩
    change c • (f*f) = g at w
    rw [← w,MvPolynomial.smul_eq_C_mul]
    exact dvd_mul_of_dvd_right (dvd_mul_right f f) _
  refine ⟨m,l,r,?_,u.free_pair i p n l e⟩
  have h : ({f*f,g} : Set (R K)) = Set.range ![g,f*f] := by
    ext x
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_range]
    constructor
    · rintro (rfl|rfl)
      · exact ⟨1,rfl⟩
      exact ⟨0,rfl⟩
    rintro ⟨j,rfl⟩
    fin_cases j
    · exact Or.inr rfl
    exact Or.inl rfl
  rw [h0_eq (u.mul u).effective.1] at s
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · rw [Submodule.span_le]
    intro t b
    rcases b with rfl|b
    · exact m
    rw [Set.mem_singleton_iff] at b
    exact b.symm ▸ l
  rw [h,finrank_span_eq_card r,Fintype.card_fin,s]

end
end EPI.Incidence.Coble
