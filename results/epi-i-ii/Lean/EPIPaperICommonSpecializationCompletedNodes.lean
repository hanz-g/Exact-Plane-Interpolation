import EPIPaperICommonSpecializationMonoOffNodes
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.Noetherian

/-! I, §7.5. A single regular germ can be found in the uncompleted local ring. Consequently the completed source charts alone rule out kernel supported on the nodes. -/

namespace EPI.FastChain.Specialization
noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.TwistedNode
open scoped AlgebraicGeometry
universe u
variable {X : Scheme.{u}} {M N : X.Modules} {U V : X.Opens} {x : X}
open IsLocalRing
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

section
/-! Choose a single element of the uncompleted maximal ideal avoiding both branch kernels. No coefficient field or approximation theorem on the stalk is needed. -/
abbrev formalRing (R : Type u) [CommRing R] [IsLocalRing R] :=
  AdicCompletion (maximalIdeal R) R

variable {B : Type*} [CommRing B]

theorem detects_nonunit (f : formalRing R →+* B) {t : formalRing R}
    (p : ¬ IsUnit t) (q : f t ≠ 0) :
    ∃ a ∈ maximalIdeal R, f (algebraMap R (formalRing R) a) ≠ 0 := by
  by_contra! h
  have y : (maximalIdeal R).map (algebraMap R (formalRing R)) ≤ RingHom.ker f :=
    Ideal.map_le_iff_le_comap.mpr (fun a ha => RingHom.mem_ker.mpr (h a ha))
  have m : t ∈ maximalIdeal (formalRing R) := p
  rw [AdicCompletion.maximalIdeal_eq_map] at m
  exact q (RingHom.mem_ker.mp (y m))

theorem detects_both (f g : formalRing R →+* B) {t : formalRing R}
    (p : ¬ IsUnit t) (q : f t ≠ 0) (r : g t ≠ 0) :
    ∃ a ∈ maximalIdeal R, f (algebraMap R (formalRing R) a) ≠ 0 ∧
      g (algebraMap R (formalRing R) a) ≠ 0 := by
  obtain ⟨a,u,l⟩ := detects_nonunit f p q
  obtain ⟨b,v,k⟩ := detects_nonunit g p r
  by_cases i : g (algebraMap R (formalRing R) a) = 0
  · by_cases j : f (algebraMap R (formalRing R) b) = 0
    · exact ⟨a+b,Ideal.add_mem _ u v,by rw [map_add,map_add,j,add_zero];exact l,
        by rw [map_add,map_add,i,zero_add];exact k⟩
    exact ⟨b,v,j,k⟩
  exact ⟨a,u,l,i⟩
end

section
/-! A nonunit with nonzero restrictions on both formal branches acts injectively on every completed special frame, including invariant columns. -/
attribute [local instance] weightModule normalizationModule pairModule
variable {K : Type u} {ι : Type*} [Field K]

theorem choose_detector (e : formalRing R ≃+* SpecialChart K) :
    ∃ a ∈ maximalIdeal R,
      nodeBranch K 0 (e (algebraMap R (formalRing R) a)) ≠ 0 ∧
      nodeBranch K 1 (e (algebraMap R (formalRing R) a)) ≠ 0 := by
  obtain ⟨t,p,q⟩ := simultaneous_lift (PowerSeries.X : PowerSeries K) PowerSeries.X rfl
  have v : ¬ IsUnit t := by
    intro u
    have l := (u.map (nodeBranch K 0)).map PowerSeries.constantCoeff
    rw [p,PowerSeries.constantCoeff_X] at l
    exact not_isUnit_zero l
  let f := (nodeBranch K 0).toRingHom.comp e.toRingHom
  let g := (nodeBranch K 1).toRingHom.comp e.toRingHom
  have y : ¬ IsUnit (e.symm t) := fun k => v (by simpa using k.map e)
  apply detects_both f g y
  · change nodeBranch K 0 (e (e.symm t)) ≠ 0
    rw [e.apply_symm_apply,p]
    exact PowerSeries.X_ne_zero
  change nodeBranch K 1 (e (e.symm t)) ≠ 0
  rw [e.apply_symm_apply,q]
  exact PowerSeries.X_ne_zero

theorem coarse_regular (s : NodeFrame K ι) (c : SpecialChart K)
    (l : nodeBranch K 0 c ≠ 0) (r : nodeBranch K 1 c ≠ 0) :
    Function.Injective (fun u : s.LocalSections => c • u) := by
  intro a b h
  have y := congrArg s.coarseLinear h
  dsimp only at y
  rw [LinearMap.map_smul,LinearMap.map_smul,pair_smul,pair_smul] at y
  apply s.coarseLinear_injective
  exact Prod.ext (funext fun i => mul_left_cancel₀ l (congrFun (congrArg Prod.fst y) i))
    (funext fun i => mul_left_cancel₀ r (congrFun (congrArg Prod.snd y) i))
end

section
/-! Descend regularity to the uncompleted finite module. Only an embedding of its completion in the mixed frame is needed. -/
attribute [local instance] weightModule normalizationModule pairModule
variable {K : Type u} {ι : Type*} [Field K]
variable {A : Type u} [AddCommGroup A] [Module R A]

theorem regular_from_completion [Module.Finite R A]
    (e : formalRing R ≃+* SpecialChart K) (s : NodeFrame K ι)
    (w : AdicCompletion (maximalIdeal R) A →ₛₗ[e.toRingHom] s.LocalSections)
    (j : Function.Injective w) :
    ∃ a : R, ¬ IsUnit a ∧ Function.Injective (fun v : A => a • v) := by
  obtain ⟨a,p,l,r⟩ := choose_detector e
  refine ⟨a,p,?_⟩
  intro u v h
  change a • u = a • v at h
  let g := AdicCompletion.of (maximalIdeal R) A
  apply AdicCompletion.of_injective (maximalIdeal R) A
  apply j
  apply coarse_regular s _ l r
  change e.toRingHom _ • w (g u) = e.toRingHom _ • w (g v)
  rw [← w.map_smulₛₗ,← w.map_smulₛₗ,algebraMap_smul,algebraMap_smul,
    ← g.map_smul,← g.map_smul,h]
end

section
/-! For a coherent source, any comparison injective off the exceptional points is mono once its completed source stalks are the prescribed mixed frames or embed in them. -/
attribute [local instance] weightModule normalizationModule pairModule
variable {K : Type u} {ι : Type*} [Field K]

theorem finite_stalk_of_affine (M : X.Modules) [M.IsFinitePresentation] (u : IsAffineOpen U)
    (x : U) : Module.Finite (X.presheaf.stalk x) (M.presheaf.stalk x) := by
  let := X.presheaf.algebra_section_stalk x
  have := u.isLocalization_stalk x
  have := M.isLocalizedModule_germₗ x u
  have := M.finitePresentation_sections_of_isAffineOpen U u
  exact Module.Finite.of_isLocalizedModule (u.primeIdealOf x).asIdeal.primeCompl (M.germₗ x)

theorem finite_stalk (M : X.Modules) [M.IsFinitePresentation] (x : X) :
    Module.Finite (X.presheaf.stalk x) (M.presheaf.stalk x) := by
  obtain ⟨U,h,p,_⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show x ∈ (⊤ : X.Opens) from Set.mem_univ _)
  exact finite_stalk_of_affine M h ⟨x,p⟩

def NodeAt (M : X.Modules) (x : X) (K : Type u) [Field K] : Prop :=
  ∃ (e : formalRing (X.presheaf.stalk x) ≃+* SpecialChart K) (n : ℕ) (s : NodeFrame K (Fin n))
    (w : AdicCompletion (maximalIdeal (X.presheaf.stalk x)) (M.presheaf.stalk x)
      →ₛₗ[e.toRingHom] s.LocalSections), Function.Injective w

theorem NodeAt.regular [IsLocallyNoetherian X] [M.IsFinitePresentation]
    (h : NodeAt M x K) : HasRegularGerm M x := by
  have := finite_stalk M x
  obtain ⟨e,_,s,w,i⟩ := h
  exact regular_from_completion e s w i

theorem mono_from_nodes [IsLocallyNoetherian X] [M.IsFinitePresentation] (φ : M ⟶ N)
    {D : Set X} (d : D.Finite) (c : ∀ x ∈ D, IsClosed ({x} : Set X))
    (h : ∀ x ∈ D, NodeAt M x K) (p : ∀ x ∉ D, Function.Injective (φ.stalkₗ x)) :
    Mono φ :=
  mono_off_finite φ d c (fun x u => (h x u).regular) p
end

end
end EPI.FastChain.Specialization
