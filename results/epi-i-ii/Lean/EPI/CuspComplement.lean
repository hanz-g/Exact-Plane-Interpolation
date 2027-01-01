import EPI.CuspNormalTest

/-! Choose any bounded complement to the old system. Its jet columns are independent. The choice does not require integral bases or row elimination on the base ring. -/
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

abbrev ambient (K : Type*) [Field K] (d : ℕ) := restrictTotalDegree (Fin 2) K d

theorem ambient_rank (K : Type*) [Field K] (d : ℕ) :
    finrank K (ambient K d) = BiranII.tri (d+1) :=
  (bounded K d).finrank_eq.symm.trans (BiranII.lower_dimension _ _)

theorem mem_ambient (t : f ∈ sections v a) : f ∈ ambient K a.1.toNat :=
  by rw [mem_restrictTotalDegree];exact (mem_sections.mp t).1

theorem lift_ambient (p : Place S K L) (t : f ∈ ambient K d) :
    ∃ g ∈ ambient L d, Coeff p f g := by
  have e : f ∈ LinearMap.range (polynomial K (d+1)) := by rwa [polynomial_range]
  obtain ⟨c,rfl⟩ := e
  choose y r using fun i => lift_value p (packSource K _ c i)
  obtain ⟨b,rfl⟩ := (packSource L _).surjective y
  exact ⟨polynomial L _ b,by rw [mem_restrictTotalDegree];exact polynomial_degree b,packed_coeff r⟩

structure Detached (v : Ten → K × K) (a : Div) (x : ι → R K) : Prop where
  bound : ∀ i, x i ∈ ambient K a.1.toNat
  free : ∀ c : ι → K, (∑ i, c i • x i) ∈ sections v a → ∀ i, c i = 0

theorem complement (v : Ten → K × K) (a : Div) :
    ∃ (n : ℕ) (x : Fin n → R K), Detached v a x ∧
      finrank K (sections v a) + n = finrank K (ambient K a.1.toNat) := by
  let A := sections v a
  let V := ambient K a.1.toNat
  have h : A ≤ V := fun _ l => mem_ambient l
  obtain ⟨U,z⟩ := Submodule.exists_isCompl A
  let W := U ⊓ V
  have j : A ⊔ W = V := by
    rw [show W = U ⊓ V from rfl,← sup_inf_assoc_of_le U h,z.sup_eq_top,top_inf_eq]
  have r : Disjoint A W := z.disjoint.mono_right inf_le_left
  let _ : Module.Finite K V := Module.Finite.equiv (bounded K _)
  let _ : Module.Finite K W := Submodule.finiteDimensional_of_le (show W ≤ V from inf_le_right)
  obtain ⟨x,y,b⟩ := list_basis W
  refine ⟨_,x,⟨fun i => (y i).2,fun c m => Fintype.linearIndependent_iff.mp b _
    (Submodule.disjoint_def.mp r _ m (W.sum_mem fun i _ => W.smul_mem _ (y i)))⟩,?_⟩
  have q := Submodule.finrank_sup_add_finrank_inf_eq A W
  rw [j,r.eq_bot,finrank_bot,add_zero] at q
  exact q.symm

end
end EPI.Incidence.Coble.Cusp
