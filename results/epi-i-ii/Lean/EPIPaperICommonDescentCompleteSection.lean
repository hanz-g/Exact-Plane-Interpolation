import EPIPaperICommonDescentHorizontalIdeal
import EPIPaperICommonPlumbingRamification

/-! I, §7.5. A complete graph retraction gives a genuine section of the scheme with the specified completed ideal. -/

namespace EPI.FastChain.Descent
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open IsLocalRing EPI.Incidence.Coble.TwistedNode
universe u
variable {K : Type u} [Field K] {R Z Y : Scheme.{u}}
open Scheme.IdealSheafData Specialization
variable {i : Z ⟶ Y} {π : Y ⟶ Spec (.of (PowerSeries K))} {b : Z ⟶ Spec (.of K)}
open Plumbing

section
/-! I, §7.5. The section of the proper curve obtained from a retraction on the stalk actually passes through the specified point. -/
theorem from_stalk {S : Type u} [CommRing S] (p : Y ⟶ Spec (.of S)) (y : Y) :
    Y.fromSpecStalk y ≫ p = Spec.map (CommRingCat.ofHom (atBase p y)) := by
  change _ = Spec.map ((Scheme.ΓSpecIso (.of S)).inv ≫ p.appTop ≫ Y.presheaf.germ ⊤ y trivial)
  rw [Spec.map_comp,Spec.map_comp,← Scheme.fromSpecStalk_toSpecΓ,Category.assoc,Category.assoc,
    ← Scheme.toSpecΓ_naturality_assoc,toSpecΓ_SpecMap_ΓSpecIso_inv,Category.comp_id]

def sectionAt (y : Y) (ρ : Y.presheaf.stalk y →+* PowerSeries K) :
    Spec (.of (PowerSeries K)) ⟶ Y :=
  Spec.map (CommRingCat.ofHom ρ) ≫ Y.fromSpecStalk y

theorem graph_section {y : Y} {ρ : Y.presheaf.stalk y →+* PowerSeries K}
    (b₀ : ∀ z, ρ (atBase π y z) = z) :
    sectionAt y ρ ≫ π = 𝟙 _ ∧ sectionAt y ρ (closedPoint (PowerSeries K)) = y := by
  have a : Function.Surjective ρ := fun z => ⟨_,b₀ z⟩
  have : IsLocalHom ρ := IsLocalHom.of_surjective ρ a
  constructor
  · rw [sectionAt,Category.assoc,from_stalk,← Spec.map_comp,← Spec.map_id]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext b₀)
  have : IsLocalHom (CommRingCat.ofHom ρ).hom := ‹IsLocalHom ρ›
  have e : Spec.map (CommRingCat.ofHom ρ) (closedPoint (PowerSeries K)) =
      closedPoint (Y.presheaf.stalk y) := Spec_closedPoint
  exact (congrArg (Y.fromSpecStalk y) e).trans Scheme.fromSpecStalk_closedPoint
end

section
/-! I, §7.5. Completion of the actual section ideal is the kernel in the complete ring. -/
variable {A D : Type u} [CommRing A] [CommRing D] [IsLocalRing A] [IsLocalRing D]
    [IsNoetherianRing A]

/-- A retraction into the base whose restriction to the local ring is
surjective cuts out precisely the completed ideal of that restriction. -/
theorem completed_kernel (θ : formalRing A →+* D)
    (h : Function.Surjective (θ.comp (algebraMap A (formalRing A)))) :
    RingHom.ker θ = (RingHom.ker (θ.comp (algebraMap A (formalRing A)))).map
      (algebraMap A (formalRing A)) := by
  let i := algebraMap A (formalRing A)
  let l := θ.comp i
  have t : Function.Surjective θ := by
    intro z
    obtain ⟨a,ha⟩ := h z
    exact ⟨i a,ha⟩
  refine le_antisymm ?_ (Ideal.map_le_iff_le_comap.mpr (le_refl _))
  intro x hx
  rw [RingHom.mem_ker] at hx
  apply closed_ideal
  intro n
  obtain ⟨a,v⟩ := near n x
  have z : l a ∈ (maximalIdeal D)^n := by
    have e := Ideal.mem_map_of_mem θ v
    rw [Ideal.map_pow,map_maximalIdeal_of_surjective θ t,map_sub,hx,zero_sub,neg_mem_iff] at e
    exact e
  rw [← map_maximalIdeal_of_surjective l h,← Ideal.map_pow,
    Ideal.mem_map_iff_of_surjective l h] at z
  obtain ⟨w,vw,ew⟩ := z
  refine ⟨i (a-w),Ideal.mem_map_of_mem i (show a-w ∈ RingHom.ker l from ?_),?_⟩
  · rw [RingHom.mem_ker,map_sub,ew,sub_self]
  have t' : i w ∈ (maximalIdeal (formalRing A))^n := by
    rw [AdicCompletion.maximalIdeal_eq_map,← Ideal.map_pow]
    exact Ideal.mem_map_of_mem i vw
  rw [map_sub,sub_sub_eq_add_sub,add_sub_right_comm]
  exact add_mem v t'
end

section
/-! I, §7.5. Return from a scheme section to its original local ring map and its scheme-theoretic ideal. -/
variable {y : Y} {σ : Spec (.of (PowerSeries K)) ⟶ Y}

theorem pull_kernel [IsClosedImmersion σ] (p : σ (closedPoint (PowerSeries K)) = y) :
    RingHom.ker (Completion.pull σ p) = σ.ker.stalkIdeal y := by
  subst y
  refine Eq.trans ?_ (σ.ker_stalkMap_of_isClosedImmersion (closedPoint (PowerSeries K)))
  ext a
  rw [RingHom.mem_ker,RingHom.mem_ker]
  have z := (ConcreteCategory.bijective_of_isIso (stalkClosedPointIso (.of (PowerSeries K))).hom).1
  change (stalkClosedPointIso (.of (PowerSeries K))).hom (σ.stalkMap _ a) = 0 ↔
    σ.stalkMap _ a = 0
  exact map_eq_zero_iff _ z

theorem pull_eq (ρ : Y.presheaf.stalk y →+* PowerSeries K) [IsLocalHom ρ]
    (p : sectionAt y ρ (closedPoint (PowerSeries K)) = y) :
    Completion.pull (sectionAt y ρ) p = ρ := by
  have : IsLocalHom (CommRingCat.ofHom ρ).hom := ‹IsLocalHom ρ›
  apply RingHom.ext
  intro a
  obtain ⟨U,h,s,rfl⟩ := Y.presheaf.exists_germ_eq a
  rw [Completion.pull_germ p h,← Completion.read_germ,← ConcreteCategory.comp_apply]
  exact ConcreteCategory.congr_hom (Scheme.germ_stalkClosedPointTo_Spec_fromSpecStalk
    (CommRingCat.ofHom ρ) U _) s
end

section
/-! I, §7.5. The completed ideal of the global horizontal section is exactly the kernel of the original complete evaluation map. -/
variable {y : Y} {σ : Spec (.of (PowerSeries K)) ⟶ Y}
variable [IsSeparated π] [IsLocallyNoetherian Y]

abbrev completedIdeal (J : Y.IdealSheafData) (y : Y) :=
  (J.stalkIdeal y).map (algebraMap (Y.presheaf.stalk y) (formalRing (Y.presheaf.stalk y)))

theorem section_ideal (θ : formalRing (Y.presheaf.stalk y) →+* PowerSeries K)
    (e : ∀ z, θ (localBase π y z) = z) :
    ∃ σ : Spec (.of (PowerSeries K)) ⟶ Y, σ ≫ π = 𝟙 _ ∧ σ (closedPoint (PowerSeries K)) = y ∧
      completedIdeal σ.ker y = RingHom.ker θ := by
  let ρ := θ.comp (algebraMap (Y.presheaf.stalk y) (formalRing (Y.presheaf.stalk y)))
  have a : Function.Surjective ρ := fun z => ⟨atBase π y z,e z⟩
  have : IsLocalHom ρ := IsLocalHom.of_surjective ρ a
  obtain ⟨b,c⟩ := graph_section (ρ:=ρ) (π:=π) (y:=y) e
  have := (sectionAt y ρ).isClosedImmersion_of_comp_eq_id b
  refine ⟨_,b,c,?_⟩
  have t := pull_kernel c
  rw [pull_eq ρ c] at t
  rw [completedIdeal,← t]
  exact (completed_kernel θ a).symm
end

end
end EPI.FastChain.Descent
