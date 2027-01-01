import EPIPaperICommonApplicationPrimitiveOverTrait
import EPIPaperICommonSpecializationRay

/-! I, A. Semilinear restriction and Nakayama for the inverse image of any linear system on the generic fibre. -/

namespace EPI.FastChain.Specialization
noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry TensorProduct
universe u
variable {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module S N]
  [IsScalarTower R S N]


section
/-! Lift a residue spanning family to generators using Nakayama, without assuming the integral module is free. -/
open Module Submodule
variable {k F T W G : Type*} [Field k] [Field F]
    [AddCommGroup T] [Module R T] [Module.Finite R T]
    [AddCommGroup W] [Module k W] [AddCommGroup G] [Module F G]
    {ρ : R →+* k} [RingHomSurjective ρ] {σ : R →+* F}

theorem lift [IsLocalRing R] {π : R} (hπ : ¬ IsUnit π)
    (f : T →ₛₗ[ρ] W) (h : ∀ x, f x = 0 → ∃ y, π • y = x)
    {ι : Type*} (u : ι → T) (hs : span k (Set.range (f ∘ u)) = ⊤) :
    span R (Set.range u) = ⊤ := by
  let J := Ideal.span {π}
  have hj := (IsLocalRing.le_maximalIdeal
    (show J ≠ ⊤ from mt Ideal.span_singleton_eq_top.mp hπ)).trans
      (IsLocalRing.ringJacobson_eq_maximalIdeal R).ge
  apply top_unique
  apply Submodule.le_of_le_smul_of_le_jacobson (Module.Finite.fg_top) hj
  have hk : LinearMap.ker f ≤ J • (⊤ : Submodule R T) := by
    intro x hx
    obtain ⟨y,rfl⟩ := h x hx
    exact Submodule.smul_mem_smul (Ideal.subset_span rfl) Submodule.mem_top
  apply le_trans _ (sup_le_sup_left hk _)
  rw [← Submodule.comap_map_eq,Submodule.map_span,← Set.range_comp,hs,Submodule.comap_top]
end

section
/-! Spanning the generic target by scalar images suffices for the rank estimate. -/
open Module Submodule
variable {k F T W G : Type*} [Field k] [Field F]
    [AddCommGroup T] [Module R T] [Module.Finite R T]
    [AddCommGroup W] [Module k W] [AddCommGroup G] [Module F G]
    {ρ : R →+* k} [RingHomSurjective ρ] {σ : R →+* F}

omit [Module.Finite R T] in
theorem generic_span {ι : Type*} [Fintype ι] (u : ι → T) (hs : span R (Set.range u) = ⊤)
    (s : T →ₛₗ[σ] G) (q : ∀ y : G, y ≠ 0 → ∃ x : T, ∃ c : F, c ≠ 0 ∧ s x = c • y) :
    Module.Finite F G ∧ finrank F G ≤ Fintype.card ι := by
  let B := span F (Set.range (s ∘ u))
  have h : span R (Set.range u) ≤ B.comap s := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact subset_span ⟨i,rfl⟩
  rw [hs] at h
  have hb : B = ⊤ := by
    apply top_unique
    intro y _
    by_cases hy : y = 0
    · exact hy.symm ▸ B.zero_mem
    obtain ⟨x,c,hc,hx⟩ := q y hy
    have t : s x ∈ B := h Submodule.mem_top
    rw [hx] at t
    simpa only [inv_smul_smul₀ hc] using B.smul_mem c⁻¹ t
  have : Module.Finite F B := Module.Finite.span_of_finite F (Set.finite_range _)
  constructor
  · exact Module.Finite.of_surjective B.subtype (by
      intro y
      exact ⟨⟨y,by rw [hb]; exact Submodule.mem_top⟩,rfl⟩)
  have g : finrank F B ≤ Fintype.card ι := finrank_range_le_card (R:=F) (s ∘ u)
  rwa [hb,finrank_top] at g
end

section
/-! A torsion-independent rank inequality. Only the image of primitive reductions counts, and the scalar fields need not coincide. -/
open Module Submodule
variable {k F T W G : Type*} [Field k] [Field F]
    [AddCommGroup T] [Module R T] [Module.Finite R T]
    [AddCommGroup W] [Module k W] [AddCommGroup G] [Module F G]
    {ρ : R →+* k} [RingHomSurjective ρ] {σ : R →+* F}

theorem residue [IsLocalRing R] {π : R} (hπ : ¬ IsUnit π)
    (f : T →ₛₗ[ρ] W) (h : ∀ x, f x = 0 → ∃ y, π • y = x)
    (s : T →ₛₗ[σ] G) (q : ∀ y : G, y ≠ 0 → ∃ x : T, ∃ c : F, c ≠ 0 ∧ s x = c • y) :
    Module.Finite F G ∧ finrank F G ≤ finrank k (LinearMap.range f) := by
  classical
  have sur : Function.Surjective f.rangeRestrict := by
    intro w
    obtain ⟨x,hx⟩ := w.property
    exact ⟨x,Subtype.ext hx⟩
  have : Module.Finite k (LinearMap.range f) := Module.Finite.of_surjective f.rangeRestrict sur
  let b := Module.finBasis k (LinearMap.range f)
  choose u hu using fun j => sur (b j)
  have e : f.rangeRestrict ∘ u = ⇑b := funext hu
  have hv := lift hπ f.rangeRestrict (fun x hx => h x (congrArg Subtype.val hx))
    u (by rw [e,b.span_eq])
  simpa only [Fintype.card_fin] using generic_span u hv s q
end

section
/-! The true restriction of global sections, with its semilinearity over any map of ground rings. -/
variable {A B : Type u} [CommRing A] [CommRing B] {ρ : A →+* B}
    {X Y : Scheme.{u}} [X.Over (Spec (.of A))] [Y.Over (Spec (.of B))]
    (V : X.Modules) {g : Y ⟶ X}
    (c : CommSq g (Y ↘ Spec (.of B)) (X ↘ Spec (.of A))
      (Spec.map (CommRingCat.ofHom ρ)))

include c in
theorem scalar (r : A) : g.appTop (baseRingToGlobalSections A X r) =
    baseRingToGlobalSections B Y (ρ r) := by
  rw [baseRingToGlobalSections_apply,← CommRingCat.comp_apply,← Scheme.Hom.comp_appTop,c.w,
    Scheme.Hom.comp_appTop,CommRingCat.comp_apply,baseRingToGlobalSections_apply]
  exact congrArg (fun z => (Y ↘ Spec (.of B)).appTop z) (ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom ρ)).symm r)

def restrict (c : CommSq g (Y ↘ Spec (.of B)) (X ↘ Spec (.of A))
    (Spec.map (CommRingCat.ofHom ρ))) :
    Γ(V,⊤) →ₛₗ[ρ] Γ((pullback g).obj V,⊤) where
  toFun := g.pullbackSections V ⊤
  map_add' := map_add _
  map_smul' := by
    intro r s
    rw [base_smul_globalSections,LinearMap.map_smulₛₗ]
    exact congrArg (fun w : Γ(Y,⊤) => w •
      (show Γ((pullback g).obj V,⊤) from g.pullbackSections V ⊤ s)) (scalar c r)
end

section
/-! Pull an arbitrary generic linear condition back to a saturated lattice. Only its image in the special fibre controls the generic dimension. -/
open Module Submodule
variable {k F T W G : Type*} [Field k] [Field F]
    [AddCommGroup T] [Module R T] [Module.Finite R T]
    [AddCommGroup W] [Module k W] [AddCommGroup G] [Module F G]
    {ρ : R →+* k} [RingHomSurjective ρ] {σ : R →+* F}

theorem subspace [IsNoetherianRing R] [IsLocalRing R] {π : R} (hπ : ¬ IsUnit π)
    (f : T →ₛₗ[ρ] W) (h : ∀ x, f x = 0 → ∃ y, π • y = x)
    (s : T →ₛₗ[σ] G) (hp : σ π ≠ 0)
    (q : ∀ y : G, y ≠ 0 → ∃ x : T, ∃ c : F, c ≠ 0 ∧ s x = c • y)
    (P : Submodule F G) :
    ∃ B : Submodule k W, (∀ w, w ∈ B ↔ ∃ x, s x ∈ P ∧ f x = w) ∧
      Module.Finite F P ∧ finrank F P ≤ finrank k B := by
  let A := P.comap s
  let r := f.domRestrict A
  let j := (s.domRestrict A).codRestrict P (fun x => x.property)
  refine ⟨LinearMap.range r,?_,residue hπ r ?_ j ?_⟩
  · intro w
    exact ⟨fun ⟨x,e⟩ => ⟨x.val,x.property,e⟩,fun ⟨x,hx,e⟩ => ⟨⟨x,hx⟩,e⟩⟩
  · intro x hx
    obtain ⟨y,hy⟩ := h x.val hx
    have t : s x.val ∈ P := x.property
    rw [← hy,map_smulₛₗ] at t
    have a : s y ∈ P := by
      simpa only [inv_smul_smul₀ hp] using P.smul_mem (σ π)⁻¹ t
    exact ⟨⟨y,a⟩,Subtype.ext hy⟩
  intro y hy
  obtain ⟨x,c,hc,hx⟩ := q y.val (fun e => hy (Subtype.ext e))
  have a : s x ∈ P := hx.symm ▸ P.smul_mem c y.property
  exact ⟨⟨x,a⟩,c,hc,Subtype.ext hx⟩
end

end
end EPI.FastChain.Specialization
