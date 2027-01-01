import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Translation

/-! I, §7.1. The complement of an arbitrary rational point has a polynomial coordinate. -/

namespace EPI.FastChain.Coordinate
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine
open IsLocalRing Polynomial
universe u
variable {K : Type u} [Field K] {R Z : Scheme.{u}}
    {ρ : R ⟶ Spec (.of K)} {p : Spec (.of K) ⟶ R}

section
/-! I, §7.1. Reading a rational point on an arbitrary polynomial chart. -/
abbrev line (K : Type u) [Field K] := Spec (.of K[X])

abbrev base (K : Type u) [Field K] : line K ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K K[X]))

def pt (a : K) : Spec (.of K) ⟶ line K := Spec.map (CommRingCat.ofHom (evalRingHom a))

@[reassoc]
theorem pt_base (a : K) : pt a ≫ base K = 𝟙 _ := by
  rw [pt,base,← Spec.map_comp,← Spec.map_id (.of K)]
  congr 1
  ext c
  simp

theorem point_of_map (v : Spec (.of K) ⟶ line K) (m : v ≫ base K = 𝟙 _) :
    ∃ a, pt a = v := by
  obtain ⟨b,rfl⟩ := Spec.map_surjective v
  rw [base,← Spec.map_comp,← Spec.map_id (.of K)] at m
  have e := Spec.map_injective m
  refine ⟨b X,?_⟩
  rw [pt]
  congr 1
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro t
    change eval (b X) (C t) = b (C t)
    rw [eval_C]
    exact (ConcreteCategory.congr_hom e t).symm
  change eval _ X = _
  rw [eval_X]

theorem read_point (j : line K ⟶ R) [IsOpenImmersion j] (u : j ≫ ρ = base K)
    (w : p ≫ ρ = 𝟙 _) (h : p (closedPoint K) ∈ Set.range j) :
    ∃ a, pt a ≫ j = p := by
  have m : Set.range p ⊆ Set.range j := by
    rintro _ ⟨t,rfl⟩
    rw [Subsingleton.elim t (closedPoint K)]
    exact h
  let v := IsOpenImmersion.lift j p m
  have k : v ≫ j = p := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨a,e⟩ := point_of_map v (by rw [← u,← Category.assoc,k,w])
  exact ⟨a,by rw [e,k]⟩
end

section
/-! I, §7.1. A translation of the opposite chart sends the chosen rational end to infinity. -/
theorem zero_of_X (q : line K) (v : X ∈ q.asIdeal) :
    q = pt 0 (closedPoint K) := by
  obtain ⟨x,hx⟩ : q ∈ Set.range (pt (0 : K)) := by
    change q ∈ Set.range (PrimeSpectrum.comap (evalRingHom (0 : K)))
    rw [range_comap_evalRingHom_zero]
    exact v
  rw [← hx,Subsingleton.elim x (closedPoint K)]

theorem opposite_zero {x : projectiveLine K}
    (h : x ∉ Set.range (polynomialChartι K 1)) :
    x = polynomialChartι K 0 (pt 0 (closedPoint K)) := by
  have e : x ∈ Set.range (polynomialChartι K 0) ∪ Set.range (polynomialChartι K 1) := by
    rw [range_polynomialChartι_union_range_polynomialChartι]
    trivial
  obtain ⟨q,rfl⟩ := e.resolve_right h
  have v : X ∈ q.asIdeal := by
    by_contra m
    exact h ((polynomialChartι_mem_range_iff K 0 q).mpr m)
  rw [zero_of_X q v]

theorem translate_infinity {t : Spec (.of K) ⟶ projectiveLine K}
    (w : t ≫ projectiveLine K ↘ Spec (.of K) = 𝟙 _)
    (h : t (closedPoint K) ∈ Set.range (polynomialChartι K 1)) :
    ∃ a, t ≫ (translationBy K a).hom = infinitySection K := by
  obtain ⟨a,rfl⟩ := read_point _ (polynomialChartι_over K 1) w h
  have k : pt a ≫ polynomialChartι K 1 = polynomialPoint K (RingHom.id K) 1 a := by
    rw [polynomialPoint_def,pt]
    have e : eval₂RingHom (RingHom.id K) a = evalRingHom a := by ext <;> simp
    rw [e]
  refine ⟨-a,?_⟩
  rw [k,polynomialPoint_comp_translationBy,RingHom.id_apply,add_neg_cancel,polynomialPoint_zero]
end

section
/-! I, §7.1. Both choices of polynomial chart give the complement of an arbitrary rational point. -/
theorem change_target {Y : Scheme.{u}} (e : R ≅ Y) (f : Z ⟶ Y) (x : R)
    (h : ∀ y, y ∈ Set.range f ↔ y ≠ e.hom x) (y : R) :
    y ∈ Set.range (f ≫ e.inv) ↔ y ≠ x := by
  have a (p : R) : e.inv (e.hom p) = p := by
    rw [← Scheme.Hom.comp_apply,e.hom_inv_id]
    rfl
  constructor
  · rintro ⟨t,rfl⟩ k
    apply (h (f t)).mp ⟨t,rfl⟩
    rw [← k,Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply e.inv e.hom,Iso.inv_hom_id]
    rfl
  intro u
  obtain ⟨t,ht⟩ := (h (e.hom y)).mpr (fun k => u (by rw [← a y,k,a]))
  exact ⟨t,by rw [Scheme.Hom.comp_apply,ht,a]⟩

theorem chart_at {t : Spec (.of K) ⟶ projectiveLine K}
    (w : t ≫ projectiveLine K ↘ Spec (.of K) = 𝟙 _) :
    ∃ j : line K ⟶ projectiveLine K, IsOpenImmersion j ∧
      j ≫ projectiveLine K ↘ Spec (.of K) = base K ∧
      ∀ y, y ∈ Set.range j ↔ y ≠ t (closedPoint K) := by
  by_cases h : t (closedPoint K) ∈ Set.range (polynomialChartι K 1)
  · obtain ⟨a,u⟩ := translate_infinity w h
    refine ⟨polynomialChartι K 0 ≫ (translationBy K a).inv,inferInstance,?_,
      change_target _ _ _ ?_⟩
    · rw [Category.assoc,← translationBy_hom_over K a, Iso.inv_hom_id_assoc]
      exact polynomialChartι_over _ _
    intro y
    change _ ↔ y ≠ (t ≫ (translationBy K a).hom) (closedPoint K)
    have m : infinitySection K (closedPoint K) = infinity K := by
      unfold infinity
      exact congrArg (fun x : Spec (.of K) => infinitySection K x) (Subsingleton.elim _ _)
    rw [u,m]
    exact not_iff_not.mp (Set.ext_iff.mp (compl_range_polynomialChartι K) y |>.trans
      (not_not.symm))
  refine ⟨polynomialChartι K 1,inferInstance,polynomialChartι_over _ _,fun y => ?_⟩
  constructor
  · rintro m rfl
    exact h m
  intro u
  by_contra a
  exact u ((opposite_zero a).trans (opposite_zero h).symm)
end

end
end EPI.FastChain.Coordinate
