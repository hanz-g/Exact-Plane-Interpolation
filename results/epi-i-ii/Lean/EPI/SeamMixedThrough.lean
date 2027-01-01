import EPI.SeamMixedTerms

/-! Homogeneous decomposition at all ten sites, and scaling over arbitrary ground algebras. -/
namespace EPI.Incidence.Coble.MixedInverse
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPIOneMarkedRees EPI.PolynomialJet Image MvPolynomial
open EPI.Incidence.Coble.NormalBase
variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
variable {e : FieldOfDefinition →+* K} {x : Point K} {j : Ten} {n : Node}
variable {p : K × K} {F G : H 3 K} {d : ℕ} {Q : Quartics (point e)}
variable {u v w : Fin 2 → A} {P R : Fin 3 → A} {a b c : A} {i k : Fin 2}

theorem sum_through {ι : Type*} (f : ι → H 3 K) (s : Finset ι)
    (l : ∀ i ∈ s, Through p d (f i)) : Through p d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [sum_empty]
    exact ⟨0,0,isHomogeneous_zero ..,isHomogeneous_zero ..,by simp⟩
  | insert i s h ih =>
    rw [sum_insert h]
    exact (l i (mem_insert_self ..)).add (ih fun j g => l j (mem_insert_of_mem g))

theorem through (p : K × K) (g : F.IsHomogeneous (d+1))
    (l : Coble.affine F ∈ markedIdeal p ^ 1) : Through p d F := by
  rw [centered_expand p g]
  apply sum_through
  intro u h
  have a := Cusp.minimum l h
  have b := (le_totalDegree h).trans ((shift_degree _ _).trans (affine_degree g))
  apply through_term
  · rw [← degree_eq]
    exact Nat.add_sub_of_le b
  exact (degree_eq u) ▸ a

theorem quartic_split (Q : Quartics (point e)) (j : Ten) (i k : Fin 2) :
    Through (site (point e) j) 3 (Q.forms i k) :=
  through _ ((Q.inv i).type k) (through_site Q j i k)

theorem scale {n : ℕ} {p : H n K} (g : p.IsHomogeneous d)
    (z : Fin n → A) (c : A) :
    aeval (c • z) p = c ^ d * aeval z p := by
  simp only [aeval_def,eval₂_eq_eval_map]
  exact (g.map _).eval_smul _ _
end
end EPI.Incidence.Coble.MixedInverse
