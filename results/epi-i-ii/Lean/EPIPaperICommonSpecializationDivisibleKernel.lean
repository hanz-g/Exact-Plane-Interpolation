import EPIPaperICommonSpecializationMarkedMap

/-! I, §7.5. Parameter torsion which disappears on the special fibre is divisible and hence zero. A single marked open suffices to test this. -/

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
/-! In a finite module over a Noetherian ring, if all parameter-power torsion vanishes on reduction then the parameter already acts injectively. -/
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (f : Module.End R A)

theorem power_torsion_divisible (h : ∀ (n : ℕ) (v : A), (f^n) v = 0 → v ∈ LinearMap.range f)
    (k n : ℕ) (v : A) (z : (f^n) v = 0) : v ∈ LinearMap.range (f^k) := by
  induction k generalizing n v with
  | zero => exact ⟨v,by rw [pow_zero];rfl⟩
  | succ k ih =>
    obtain ⟨w,rfl⟩ := h n v z
    have q : (f^(n+1)) w = 0 := by rw [pow_succ]; exact z
    obtain ⟨u,rfl⟩ := ih (n+1) w q
    exact ⟨u,by rw [pow_succ'];rfl⟩

theorem regular_of_divisible_torsion [IsNoetherian R A]
    (h : ∀ (n : ℕ) (v : A), (f^n) v = 0 → v ∈ LinearMap.range f) :
    Function.Injective f := by
  rw [injective_iff_map_eq_zero]
  intro v z
  obtain ⟨k,d,p⟩ := (f.eventually_disjoint_ker_pow_range_pow.and
    (Filter.eventually_ge_atTop 1)).exists
  have u : v ∈ LinearMap.ker (f^k) := by
    rw [LinearMap.mem_ker]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le p
    rw [add_comm,pow_add,pow_one,mul_apply_eq_comp,z,_root_.map_zero]
  exact (Submodule.disjoint_def.mp d) v u
    (power_torsion_divisible f h k 1 v (by rw [pow_one];exact z))
end

section
/-! Every open of the special curve detects sections by its intersection with the marked chart. Completed node depth suffices even when the sheaf is not locally free. -/
theorem restriction_identity (M : X.Modules) (U : X.Opens)
    (V : X.Opens) (v : V ≤ U) :
    Function.Bijective (((restrictAdjunction U.ι).unit.app M).app V) := by
  have e : U.ι ''ᵁ (U.ι ⁻¹ᵁ V) = V := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf,Scheme.Opens.opensRange_ι,inf_eq_right.mpr v]
  let j : U.ι ''ᵁ (U.ι ⁻¹ᵁ V) ⟶ V := homOfLE (U.ι.image_preimage_le V)
  have : IsIso j := by rw [Subsingleton.elim j (eqToHom e)];infer_instance
  exact ConcreteCategory.bijective_of_isIso (M.presheaf.map j.op)

def DenseDetection (M : X.Modules) (U : X.Opens) : Prop :=
  ∀ (V : X.Opens), Function.Injective (M.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op)

theorem detect_from_unit (M : X.Modules) (U : X.Opens)
    [Mono ((restrictAdjunction U.ι).unit.app M)] :
    DenseDetection M U := by
  intro V s t e
  let f := (restrictAdjunction U.ι).unit.app M
  have b : Function.Injective (f.app V) :=
    (ModuleCat.mono_iff_injective _).mp ((sectionsFunctor V).map_mono f)
  apply b
  let j : U.ι ''ᵁ (U.ι ⁻¹ᵁ V) ⟶ V := homOfLE (U.ι.image_preimage_le V)
  have q : U.ι ''ᵁ (U.ι ⁻¹ᵁ V) ≤ U ⊓ V := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf,Scheme.Opens.opensRange_ι]
  let k : U ⊓ V ⟶ V := homOfLE inf_le_right
  change M.presheaf.map j.op s = M.presheaf.map j.op t
  rw [Subsingleton.elim j (homOfLE q ≫ k),op_comp,M.presheaf.map_comp,
    ConcreteCategory.comp_apply,ConcreteCategory.comp_apply]
  exact congrArg (M.presheaf.map (homOfLE q).op) e

theorem dense_at_nodes [IsIntegral X] [IsLocallyNoetherian X] [M.IsFinitePresentation]
    {K : Type u} [Field K] {D : Set X} (d : D.Finite) (c : ∀ x ∈ D, IsClosed ({x} : Set X))
    (w : ∀ x ∈ D, NodeAt M x K)
    (t : ∀ x ∉ D, Module.IsTorsionFree (X.presheaf.stalk x) (M.presheaf.stalk x))
    (u : Nonempty U) : DenseDetection M U := by
  obtain ⟨⟨x,v⟩⟩ := u
  have : Mono ((restrictAdjunction U.ι).unit.app M) :=
    mono_by_one_open (M:=M) ((restrictAdjunction U.ι).unit.app M) d c w t ((genericPoint_specializes x).mem_open U.isOpen v)
      (fun y b => (Hom.stalkₗ_bijective_of_bijective_app _ (restriction_identity M U) b).1)
  exact detect_from_unit M U
end

section
/-! If the parameter map is injective on one marked affine and the special sheaf is detected there, every parameter-power torsion section dies on reduction. -/
theorem support_of_power (f : M ⟶ M) (j : U ⟶ V)
    (p : Function.Injective (f.app U)) (n : ℕ) (s : Γ(M,V))
    (h : (((sectionsFunctor V).map f).hom ^ n) s = 0) :
    M.presheaf.map j.op s = 0 := by
  induction n generalizing s with
  | zero =>
    rw [pow_zero] at h
    change s = 0 at h
    rw [h,map_zero]
  | succ n ih =>
    apply p
    rw [Hom.naturality_apply,map_zero]
    apply ih (f.app V s)
    rw [pow_succ] at h
    exact h

theorem annihilated_on_reduction {Z : Scheme.{u}} {i : Z ⟶ X} [M.IsQuasicoherent]
    (t : Γ(X,⊤)) (a : IsAffineOpen U)
    (p : Function.Injective ((M.globalSectionsSmul t).app U))
    (d : DenseDetection ((pullback i).obj M) (i ⁻¹ᵁ U)) (n : ℕ) (s : Γ(M,V))
    (h : (((sectionsFunctor V).map (M.globalSectionsSmul t)).hom ^ n) s = 0) :
    i.pullbackSections M V s = 0 := by
  let f := M.globalSectionsSmul t
  let j : U ⊓ V ⟶ V := homOfLE inf_le_right
  have b : Function.Injective (f.app (U ⊓ V)) :=
    section_injective f (fun y m => injective_stalk_at_affine a p ⟨y,m.1⟩)
  have w := support_of_power f j b n s h
  apply d (i ⁻¹ᵁ V)
  rw [map_zero]
  have q := (i.pullbackSections_restrict M V j s).symm
  change i.pullbackSections M _ (M.presheaf.map j.op s) =
    ((pullback i).obj M).presheaf.map (EPI.FastChain.LineCover.subchart i j).op
      (i.pullbackSections M _ s) at q
  rw [w,_root_.map_zero] at q
  exact q.symm
end

section
/-! A marked affine test of the parameter and injectivity on restriction of the special sheaf imply parameter regularity everywhere, including singular points. -/
variable {Z : Scheme.{u}} {i : Z ⟶ X} [IsClosedImmersion i]
open EPI.ActualPrincipalSpecialization TauCeti.AlgebraicGeometry

set_option maxRecDepth 3500 in
theorem divisible_on_affine [M.IsQuasicoherent] (a : IsAffineOpen U) {r : Γ(X,U)}
    (k : i.ker.ideal ⟨U,a⟩ = Ideal.span {r}) (s : Γ(M,U))
    (h : i.pullbackSections M U s = 0) : ∃ y : Γ(M,U), r • y = s := by
  let W := i ⁻¹ᵁ U
  let P := (pullback i).obj M
  let : Algebra Γ(X,U) Γ(Z,W) := (i.app U).hom.toAlgebra
  let : Module Γ(X,U) Γ(P,W) := Module.compHom _ (algebraMap Γ(X,U) Γ(Z,W))
  have : IsScalarTower Γ(X,U) Γ(Z,W) Γ(P,W) := .of_algebraMap_smul fun _ _ => rfl
  let f : Γ(M,U) →ₗ[Γ(X,U)] Γ(P,W) :=
    { toFun := i.pullbackSections M U
      map_add' := map_add _
      map_smul' := (i.pullbackSections M U).map_smulₛₗ }
  have b : IsBaseChange Γ(Z,W) f := IsBaseChange.of_equiv
    (i.pullbackSectionsEquiv M a (a.preimage i)) (i.pullbackSectionsEquiv_one_tmul M a (a.preimage i))
  rw [Scheme.Hom.ker_apply] at k
  exact ((principal b (i.app_surjective U a) k).2 s).mp h

theorem parameter_regular_from_mark [IsLocallyNoetherian X] [M.IsFinitePresentation]
    (t : Γ(X,⊤)) (a : IsAffineOpen U) (p : Function.Injective ((M.globalSectionsSmul t).app U))
    (d : DenseDetection ((pullback i).obj M) (i ⁻¹ᵁ U))
    (k : ∀ V : X.affineOpens, i.ker.ideal V = Ideal.span {X.presheaf.map V.val.leTop.op t}) :
    Mono (M.globalSectionsSmul t) := by
  apply regular_on_affines
  intro V
  have : Module.Finite Γ(X,V.val) ((sectionsFunctor V.val).obj M) :=
    M.finite_sections_of_isAffineOpen V.val V.property
  have := IsLocallyNoetherian.component_noetherian V
  let f := ((sectionsFunctor V.val).map (M.globalSectionsSmul t)).hom
  have y : Function.Injective f := by
    apply regular_of_divisible_torsion
    intro n s h
    have w := annihilated_on_reduction t a p d n s h
    obtain ⟨v,e⟩ := divisible_on_affine V.property (k V) s w
    exact ⟨v,(native_scalar_app_eq_smul M t V.val v).trans e⟩
  intro u v h
  exact y ((native_scalar_app_eq_smul M t V.val u).trans
    (h.trans (native_scalar_app_eq_smul M t V.val v).symm))
end

end
end EPI.FastChain.Specialization
