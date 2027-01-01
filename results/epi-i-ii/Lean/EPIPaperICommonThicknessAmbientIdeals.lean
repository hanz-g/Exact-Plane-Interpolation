import EPIPaperICommonThicknessComponentCuts

/-! I, §7.1. Recover all component ideals inside the regular surface from the ambient closed immersions. -/

namespace EPI.FastChain.Thickness
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory IsLocalRing
open scoped AlgebraicGeometry
open TauCeti.AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {E X Y : Scheme.{u}}

section
/-! I, §7.1. Recover component and uniformizer ideals on the regular surface from the ambient decomposition. -/
open EPI.Incidence.Marked (Label)
open EPI.Incidence.Coble.FastContacts
open Scheme.IdealSheafData
open Plumbing TopologicalSpace
open EPI.Incidence.Coble.Thickness (time time0 parameter)
open EPI.Incidence.Coble.Hypersurface (principal)
open EPI.Incidence.Coble.TwoBranches (stalk_finite support_range)
variable {D : Scheme.{u}} {ι : X ⟶ D}

theorem time_at_base (p : X ⟶ Spec (.of (PowerSeries K))) (x : X) :
    atBase p x PowerSeries.X = time p x := by
  have e := Spec.algebraMap_stalkIso_inv_assoc (R:=.of (PowerSeries K)) (p x) (p.stalkMap x)
  have e' := e.trans (_ ≫= Scheme.Hom.germ_stalkMap p ⊤ x trivial)
  exact (congrArg (fun u => CommRingCat.Hom.hom u PowerSeries.X) e').symm

theorem recover_axis [IsClosedImmersion ι] (j : E ⟶ X) [IsClosedImmersion j] (x : X) :
    (j.ker.stalkIdeal x).comap (ι.stalkMap x).hom = (j ≫ ι).ker.stalkIdeal (ι x) := by
  by_cases hx : x ∈ Set.range j
  · obtain ⟨p,rfl⟩ := hx
    rw [← j.ker_stalkMap_of_isClosedImmersion,RingHom.comap_ker]
    have w := (j ≫ ι).ker_stalkMap_of_isClosedImmersion p
    rw [Scheme.Hom.stalkMap_comp] at w
    exact w
  have h : ι x ∉ Set.range (j ≫ ι) := by
    rintro ⟨a,t⟩
    exact hx ⟨a,ι.isClosedEmbedding.injective t⟩
  rw [j.stalkIdeal_ker_eq_top_of_notMem_range hx,Ideal.comap_top,
    (j ≫ ι).stalkIdeal_ker_eq_top_of_notMem_range h]

theorem recover_time [IsClosedImmersion ι] (p : D ⟶ Spec (.of (PowerSeries K))) (x : X) :
    (Ideal.span {atBase (ι ≫ p) x PowerSeries.X}).comap (ι.stalkMap x).hom =
      (ι.ker ⊔ (principal (PowerSeries.X : PowerSeries K)).comap p).stalkIdeal (ι x) := by
  rw [time_at_base,← parameter,comap_comp,stalkIdeal_comap,
    Ideal.comap_map_of_surjective _ (ι.stalkMap_surjective x),← RingHom.ker_eq_comap_bot,
    ι.ker_stalkMap_of_isClosedImmersion,stalkIdeal_sup,sup_comm]
end

section
/-! I, §7.1. Recover the scheme-theoretic union and membership in each branch of the ambient model. -/
open EPI.Incidence.Marked (Label)
open EPI.Incidence.Coble.FastContacts
open Scheme.IdealSheafData
open Plumbing TopologicalSpace
open EPI.Incidence.Coble.Thickness (time time0 parameter)
open EPI.Incidence.Coble.Hypersurface (principal)
open EPI.Incidence.Coble.TwoBranches (stalk_finite support_range)
variable {D : Scheme.{u}} {ι : X ⟶ D}
variable [IsClosedImmersion ι]

theorem recover_all (j : Vertex → (E ⟶ X)) [∀ v, IsClosedImmersion (j v)]
    (p : D ⟶ Spec (.of (PowerSeries K)))
    (eq : ι.ker ⊔ (principal (PowerSeries.X : PowerSeries K)).comap p =
      ⨅ v, (j v ≫ ι).ker) (x : X) :
    Ideal.span {atBase (ι ≫ p) x PowerSeries.X} = ⨅ v, (j v).ker.stalkIdeal x := by
  apply Ideal.comap_injective_of_surjective _ (ι.stalkMap_surjective x)
  rw [recover_time,eq,stalk_finite,Ideal.comap_iInf]
  exact iInf_congr fun v => (recover_axis (j v) x).symm

theorem effective_range (j : E ⟶ X) [IsClosedImmersion j] (x : X) :
    x ∈ Set.range j ↔ ι x ∈ (j ≫ ι).ker.support := by
  rw [← SetLike.mem_coe,support_range]
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨a,rfl⟩
  rintro ⟨a,t⟩
  exact ⟨a,ι.isClosedEmbedding.injective t⟩
end

end
end EPI.FastChain.Thickness
