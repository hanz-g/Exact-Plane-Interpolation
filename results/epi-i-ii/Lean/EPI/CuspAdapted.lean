import EPI.CuspComplement

/-! Direct sum of a bounded jet complement and an old kernel basis. A compatible list is a basis in both fibers, with specializing coordinates. -/
namespace EPI.Incidence.Coble.Cusp
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPI.Incidence.Coble.Torsion
variable {K L S : Type*} [Field K] [Field L] [CommRing S]

open EPIOneMarkedRees MvPolynomial EPI.PolynomialJet
variable {p : Place S K L} {f r : R K} {g s : R L} {a : Div}
    {v : Ten → K × K} {w : Ten → L × L}

open Image EPI.Leading
variable {e : FieldOfDefinition →+* K}

open Module EPIShared.ActualAtSitesMatrix
variable {n k d : ℕ} {ι : Type} [Fintype ι]

variable {κ : Type} [Fintype κ] {x : ι → R K} {y : ι → R L}

theorem Detached.independent (t : Detached v a x) {z : κ → R K}
    (h : ∀ i, z i ∈ sections v a) (b : LinearIndependent K z) :
    LinearIndependent K (Sum.elim z x) := by
  rw [Fintype.linearIndependent_iff]
  intro c e
  rw [Fintype.sum_sum_type] at e
  simp only [Sum.elim_inl,Sum.elim_inr] at e
  have r : ∀ i, c (Sum.inr i) = 0 := by
    apply t.free (fun i => c (Sum.inr i))
    rw [eq_neg_of_add_eq_zero_right e]
    exact (sections v a).neg_mem ((sections v a).sum_mem fun i _ =>
      (sections v a).smul_mem _ (h i))
  simp only [r,zero_smul,sum_const_zero,add_zero] at e
  rintro (i|i)
  · exact Fintype.linearIndependent_iff.mp b (fun j => c (Sum.inl j)) e i
  exact r i

theorem poly_independent (h : ∀ i, Coeff p (x i) (y i)) (t : LinearIndependent K x) :
    LinearIndependent L y := by
  have z : (polynomialLink p).toLink.Reflects ⊤ ⊤ := by
    intro _ _ _ _ _ _ u b _ _ _ _ a c e
    exact polynomial_coordinates u b a c e
  exact z.independent (fun _ => Submodule.mem_top) (fun _ => Submodule.mem_top) h t

theorem coordinates_ambient (h : ∀ i, Coeff p (x i) (y i)) (t : LinearIndependent K x)
    (b : ∀ i, y i ∈ ambient L d) (c : Fintype.card ι = BiranII.tri (d+1))
    (l : Coeff p f g) (r : g ∈ ambient L d) :
    ∃ (a : ι → K) (z : ι → L), (∑ i, a i • x i) = f ∧
      (∑ i, z i • y i) = g ∧ ∀ i, Related p (a i) (z i) := by
  let _ : Module.Finite L (ambient L d) := Module.Finite.equiv (bounded L d)
  have j : Submodule.span L (Set.range y) ≤ ambient L d := Submodule.span_le.mpr
    (by rintro _ ⟨i,rfl⟩;exact b i)
  have u := Submodule.eq_of_le_of_finrank_le j (by
    rw [finrank_span_eq_card (poly_independent h t),ambient_rank,c])
  obtain ⟨z,w⟩ := (Submodule.mem_span_range_iff_exists_fun L).mp
    (show g ∈ Submodule.span L (Set.range y) by rwa [u])
  obtain ⟨a,q,e⟩ := polynomial_coordinates h t l z w
  exact ⟨a,z,q,w,e⟩

theorem coeff_sum_pair (h : ∀ i, Coeff p (x i) (y i))
    {a : ι → K} {z : ι → L} (l : ∀ i, Related p (a i) (z i)) :
    Coeff p (∑ i, a i • x i) (∑ i, z i • y i) := by
  exact (polynomialLink p).toLink.sum _ fun i _ => (polynomialLink p).smul (l i) (h i)

end
end EPI.Incidence.Coble.Cusp
