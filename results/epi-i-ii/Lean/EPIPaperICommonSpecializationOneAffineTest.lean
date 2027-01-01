import EPIPaperICommonSpecializationCompletedNodes

/-! I, §7.5. Extend the injection test from one nonempty affine to the whole integral curve, using torsion-freeness off the nodes and completed frame embeddings at them. -/

namespace EPI.FastChain.Specialization
noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.TwistedNode
open scoped AlgebraicGeometry
universe u
variable {X : Scheme.{u}} {M N : X.Modules} {U V : X.Opens} {x : X}

section
/-! For a torsion-free sheaf off the nodes it suffices to test the morphism on any one dense open. The proof permits non-free completed node modules. -/
theorem DetectsAt.injective [M.IsQuasicoherent] {φ : M ⟶ N} (h : DetectsAt φ x) :
    Function.Injective (φ.stalkₗ x) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨W,y,s,rfl⟩ := M.presheaf.exists_germ_eq a
  rw [Hom.stalkₗ_germ,← map_zero (ConcreteCategory.hom (N.presheaf.germ W x y))] at ha
  obtain ⟨V,v,i,_,e⟩ := N.presheaf.germ_eq x y y _ _ ha
  rw [map_zero,← Hom.naturality_apply] at e
  have w := h.section v (e.trans (map_zero (ConcreteCategory.hom (φ.app V))).symm)
  rw [TopCat.Presheaf.germ_res_apply,map_zero] at w
  exact w

theorem detect_on_integral [IsIntegral X]
    [Module.IsTorsionFree (X.presheaf.stalk x) (M.presheaf.stalk x)] {φ : M ⟶ N}
    (u : genericPoint X ∈ U) (h : ∀ y ∈ U, Function.Injective (φ.stalkₗ y)) :
    DetectsAt φ x := by
  obtain ⟨V,k,v,_⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show x ∈ (⊤ : X.Opens) from Set.mem_univ _)
  have p := (genericPoint_specializes x).mem_open V.isOpen v
  obtain ⟨a,i,j⟩ := IsAffineOpen.exists_basicOpen_le k (⟨_,u⟩ : U) p
  have z : a ≠ 0 := by
    intro e
    have w := (X.mem_basicOpen a _ p).mp j
    rw [e,map_zero] at w
    exact not_isUnit_zero w
  have q : X.presheaf.germ V x v a ≠ 0 :=
    fun e => z (germ_injective_of_isIntegral X x v (e.trans (map_zero _).symm))
  exact ⟨V,v,a,smul_right_injective _ q,fun y w => h y (i w)⟩

theorem mono_by_one_open [IsIntegral X] [IsLocallyNoetherian X] [M.IsFinitePresentation]
    {K : Type u} [Field K] (φ : M ⟶ N) {D : Set X} (d : D.Finite)
    (c : ∀ x ∈ D, IsClosed ({x} : Set X)) (w : ∀ x ∈ D, NodeAt M x K)
    (t : ∀ x ∉ D, Module.IsTorsionFree (X.presheaf.stalk x) (M.presheaf.stalk x))
    (u : genericPoint X ∈ U) (h : ∀ y ∈ U, Function.Injective (φ.stalkₗ y)) :
    Mono φ := by
  apply mono_from_nodes φ d c w
  intro y j
  have := t y j
  exact (detect_on_integral (x:=y) u h).injective
end

section
/-! For a coherent source with the indicated completed nodes, a single injective map of sections over a nonempty affine forces a global monomorphism. -/
theorem injective_stalk_at_affine [M.IsQuasicoherent] [N.IsQuasicoherent]
    {φ : M ⟶ N} (h : IsAffineOpen U) (i : Function.Injective (φ.app U))
    (x : U) : Function.Injective (φ.stalkₗ x) := by
  let S := (h.primeIdealOf x).asIdeal.primeCompl
  let := X.presheaf.algebra_section_stalk x
  have := M.isLocalizedModule_germₗ x h
  have := N.isLocalizedModule_germₗ x h
  let w := (φ.stalkₗ x).restrictScalars Γ(X,U)
  apply IsLocalizedModule.injective_of_map_eq S (M.germₗ x) (g:=w)
  intro s t e
  have a : N.germₗ x (φ.app U s) = N.germₗ x (φ.app U t) := by
    rw [germₗ_apply,germₗ_apply,← Hom.stalkₗ_germ,← Hom.stalkₗ_germ]
    exact e
  obtain ⟨c,k⟩ := (IsLocalizedModule.eq_iff_exists S (N.germₗ x)).mp a
  apply (IsLocalizedModule.eq_iff_exists S (M.germₗ x)).mpr
  refine ⟨c,i ?_⟩
  rw [Submonoid.smul_def,Submonoid.smul_def]
  exact (((sectionsFunctor U).map φ).hom.map_smul c.val s).trans (k.trans (((sectionsFunctor U).map φ).hom.map_smul c.val t).symm)

theorem mono_by_affine_frame [IsIntegral X] [IsLocallyNoetherian X] [M.IsFinitePresentation]
    [N.IsQuasicoherent] {K : Type u} [Field K] (φ : M ⟶ N) {D : Set X} (d : D.Finite)
    (c : ∀ x ∈ D, IsClosed ({x} : Set X)) (w : ∀ x ∈ D, NodeAt M x K)
    (t : ∀ x ∉ D, Module.IsTorsionFree (X.presheaf.stalk x) (M.presheaf.stalk x))
    (a : IsAffineOpen U) (u : Nonempty U) (h : Function.Injective (φ.app U)) :
    Mono φ := by
  obtain ⟨⟨x,l⟩⟩ := u
  apply mono_by_one_open φ d c w t ((genericPoint_specializes x).mem_open U.isOpen l)
  exact fun y m => injective_stalk_at_affine a h ⟨y,m⟩
end

end
end EPI.FastChain.Specialization
