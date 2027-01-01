import EPIPaperICommonPlumbingClosedFibre
import TauCeti.RingTheory.MvPowerSeries.Evaluation.Basic
import TauCeti.RingTheory.MvPowerSeries.Ideal.Basic
import TauCeti.RingTheory.AdicCompletion.Sup
import TauCeti.RingTheory.Node.Completed

/-! I, §7.1. Evaluation at the two lifted coordinates reaches the entire completed local ring. -/

namespace EPI.FastChain.Plumbing
noncomputable section
set_option autoImplicit false
open IsLocalRing EPI.Incidence.Coble.TwistedNode
universe u
variable {K : Type u} [Field K]
    {A B : Type u} [CommRing A] [CommRing B] {I : Ideal A}
open PowerSeries

section
/-! I, §7.1. Uniqueness of two-variable evaluation by successive approximation. -/
theorem range_two {D : Type u} (g : Fin 2 → D) : Set.range g = {g 0,g 1} := by
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp
  rintro (e|e)
  · exact ⟨0,e.symm⟩
  exact ⟨1,Eq.symm (show z = g 1 from e)⟩

theorem split_two (p : MvPowerSeries (Fin 2) A) :
    ∃ a : A, ∃ s t, p = MvPowerSeries.C a + s * MvPowerSeries.X 0 + t * MvPowerSeries.X 1 := by
  let a := MvPowerSeries.constantCoeff p
  have h : p - MvPowerSeries.C a ∈ Ideal.span (Set.range MvPowerSeries.X) :=
    MvPowerSeries.mem_span_range_X_iff.mpr (by simp [a])
  rw [range_two,Ideal.mem_span_pair] at h
  obtain ⟨s,t,h⟩ := h
  exact ⟨a,s,t,by rw [add_assoc,h]; abel⟩

/-- Equality on both variables and all coefficients suffices when their images
lie in a separated ideal. No choice of topology for the coefficients is needed. -/
theorem two_ext {J : Ideal B} [IsHausdorff J B]
    (l m : MvPowerSeries (Fin 2) A →+* B)
    (c : ∀ a : A, l (MvPowerSeries.C a) = m (MvPowerSeries.C a))
    (x : ∀ i, l (MvPowerSeries.X i) = m (MvPowerSeries.X i))
    (h : ∀ i, m (MvPowerSeries.X i) ∈ J) : l = m := by
  refine RingHom.ext fun p => sub_eq_zero.mp (all_powers (I:=J) ?_)
  intro n
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    obtain ⟨a,s,t,rfl⟩ := split_two p
    simp only [map_add,map_mul,c,x,pow_succ]
    rw [add_sub_add_comm,add_sub_add_comm,sub_self,zero_add,← sub_mul,← sub_mul]
    exact add_mem (Ideal.mul_mem_mul (ih s) (h 0)) (Ideal.mul_mem_mul (ih t) (h 1))
end

section
/-! I, §7.1. Coefficients reach every class modulo the two lifted axes. -/
variable {r : PowerSeries K →+* A} {f : A →+* SpecialChart K}
variable [IsLocalRing A] [IsNoetherianRing A] {x y : A}

theorem Cut.residue (d : Cut r f) (u : f x = axis K 0) (v : f y = axis K 1) :
    Function.Surjective ((Ideal.Quotient.mk (Ideal.span {x,y})).comp r) := by
  let J := Ideal.span ({x,y} : Set A)
  let p := Ideal.Quotient.mk J
  let g := p.comp r
  have : IsHausdorff ((maximalIdeal A).map (algebraMap A (A ⧸ J))) (A ⧸ J) :=
    IsHausdorff.map_algebraMap_iff.mpr inferInstance
  have : IsHausdorff ((maximalIdeal (PowerSeries K)).map g) (A ⧸ J) := by
    apply IsHausdorff.of_le (I:=(maximalIdeal A).map p)
    dsimp only [g]
    rw [← Ideal.map_map,PowerSeries.maximalIdeal_eq_span_X,Ideal.map_span,
      Set.image_singleton]
    exact Ideal.map_mono (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr d.nonunit))
  have : IsPrecomplete (maximalIdeal (PowerSeries K)) (PowerSeries K) := by
    rw [PowerSeries.maximalIdeal_eq_span_X]
    infer_instance
  apply surjective_of_mk_map_comp_surjective (I:=maximalIdeal (PowerSeries K)) g
  intro z
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨k,s,t,c,rfl⟩ := d.split u v a
  have hx : p x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hy : p y = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  refine ⟨C k,?_⟩
  apply Eq.symm
  apply Ideal.Quotient.eq.mpr
  change p _ - p (r (C k)) ∈ _
  rw [map_add,map_add,map_add,map_mul,map_mul,map_mul,hx,hy,zero_mul,zero_mul,
    add_zero,add_zero,add_sub_cancel_left]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem g (by
    rw [PowerSeries.maximalIdeal_eq_span_X]
    exact Ideal.mem_span_singleton_self _))
end

section
/-! I, §7.1. Evaluation at the lifted coordinates is onto. -/
variable {r : PowerSeries K →+* A} {f : A →+* SpecialChart K}
variable [IsLocalRing A] [IsNoetherianRing A] {x y : A} [IsAdicComplete (maximalIdeal A) A]

theorem Cut.presentation (d : Cut r f) (u : f x = axis K 0) (v : f y = axis K 1) :
    ∃ φ : MvPowerSeries (Fin 2) (PowerSeries K) →+* A, Function.Surjective φ ∧
      φ.comp MvPowerSeries.C = r ∧ φ (MvPowerSeries.X 0) = x ∧ φ (MvPowerSeries.X 1) = y := by
  have hx : x ∈ maximalIdeal A := by
    intro a
    have h := (a.map f).map (nodeBranch K 1)
    rw [u,other_axis one_ne_zero] at h
    exact not_isUnit_zero h
  have hy : y ∈ maximalIdeal A := by
    intro a
    have h := (a.map f).map (nodeBranch K 0)
    rw [v,other_axis zero_ne_one] at h
    exact not_isUnit_zero h
  have : IsAdicComplete (Ideal.span {x,y}) A := IsAdicComplete.span_pair_of_mem hx hy
  obtain ⟨φ,hφ,t,h⟩ := MvPowerSeries.exists_surjective_ringHom_of_isAdicComplete r
    (d.residue u v) ![x,y] (by rw [range_two]; rfl)
  exact ⟨φ,hφ,t,h 0,h 1⟩
end

end
end EPI.FastChain.Plumbing
