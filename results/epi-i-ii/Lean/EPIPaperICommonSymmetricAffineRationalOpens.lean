import EPIPaperICommonSymmetricAffinePolynomialCover

/-! Density and simultaneous nonemptiness in the Zariski topology on affine tuples -/

namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
universe u v
open CategoryTheory AlgebraicGeometry TopologicalSpace
open Scheme.Modules IsLocalRing
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open scoped AlgebraicGeometry Polynomial
variable {K : Type u} [Field K] {X Y : Scheme.{u}}
open Hartogs
attribute [local instance] Hartogs.over openAlgebra globalSectionsBaseModule
attribute [local instance 2100] Field.toCommRing
open Filter
variable {ι : Type v}
variable {σ : Type}
open scoped Topology

section
/-! Zariski topology on affine tuples and density of each nonempty open over an infinite field -/
namespace AffineParameters

/-- The topology on K-points induced by prime spectrum. -/
abbrev zariski (σ : Type) (K : Type u) [Field K] : TopologicalSpace (σ → K) :=
  TopologicalSpace.induced point inferInstance

attribute [local instance 2100] zariski

theorem neighbourhood (a : σ → K) : 𝓝 a = around a := nhds_induced _ _

theorem isOpen_iff {U : Set (σ → K)} :
    IsOpen U ↔ ∀ a ∈ U, ∀ᶠ t in around a, t ∈ U := by
  rw [isOpen_iff_mem_nhds]
  simp only [neighbourhood]
  exact Iff.rfl

theorem meet [Infinite K] {U V : Set (σ → K)}
    (o : IsOpen U) (q : IsOpen V) (u : U.Nonempty) (v : V.Nonempty) : (U ∩ V).Nonempty := by
  obtain ⟨a,ha⟩ := u
  obtain ⟨b,hb⟩ := v
  obtain ⟨p,x,i⟩ := principal.mp ((isOpen_iff.mp o) a ha)
  obtain ⟨r,y,j⟩ := principal.mp ((isOpen_iff.mp q) b hb)
  have hp : p ≠ 0 := fun e => x (by rw [e,map_zero])
  have hr : r ≠ 0 := fun e => y (by rw [e,map_zero])
  by_contra f
  apply mul_ne_zero hp hr
  apply MvPolynomial.funext
  intro t
  rw [map_mul,map_zero]
  by_contra h
  exact f ⟨t,i t (left_ne_zero_of_mul h),j t (right_ne_zero_of_mul h)⟩

theorem dense [Infinite K] {U : Set (σ → K)} (o : IsOpen U) (u : U.Nonempty) :
    Dense U := by
  apply dense_iff_inter_open.mpr
  intro V q v
  exact meet q o v u
end AffineParameters
end

section
/-! Any finite collection of nonempty opens on the same affine space is simultaneously attainable -/
namespace AffineParameters

attribute [local instance 2100] zariski

theorem finite_meet [Infinite K] (U : ι → Set (σ → K)) (S : Finset ι)
    (q : ∀ i ∈ S, IsOpen (U i) ∧ (U i).Nonempty) :
    IsOpen {t | ∀ i ∈ S, t ∈ U i} ∧ ({t | ∀ i ∈ S, t ∈ U i} : Set (σ → K)).Nonempty := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S h ih =>
    obtain ⟨m,n⟩ := ih (fun j hj => q j (Finset.mem_insert_of_mem hj))
    obtain ⟨w,y⟩ := q i (Finset.mem_insert_self _ _)
    have e : {t | ∀ j ∈ Insert.insert i S, t ∈ U j} =
        U i ∩ {t | ∀ j ∈ S, t ∈ U j} := by
      ext x
      simp only [Set.mem_ofPred_eq,Finset.forall_mem_insert,Set.mem_inter_iff]
    rw [e]
    exact ⟨w.inter m,meet w m y n⟩
end AffineParameters
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
