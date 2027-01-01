import EPI.SeamProductCRT

/-! Under arbitrary coefficient base change the product isomorphism carries each label to the identical factor. -/
namespace EPI.Incidence.Coble.BridgeProduct
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.Moments EPI.Incidence.Coble.LabelFrame EPI.Incidence.Coble.NewtonFrame
open EPI.Incidence.Coble.SplitSections
open EPI.Incidence.Coble.ProjectiveRows
open Polynomial Bridge
variable {A B K : Type*} [CommRing A] [CommRing B] [Field K] {e : FieldOfDefinition →+* K}
variable {ι : Type*} [Fintype ι] {f : ι → A} {i j : ι} {σ : A →+* B}

theorem nodes_map (f : ι → A) (σ : A →+* B) :
    (nodes f univ).map σ = nodes (σ ∘ f) univ := by
  simp only [nodes,Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X,
    Polynomial.map_C,Function.comp_apply]

def pull (f : ι → A) (σ : A →+* B) : RootAlgebra f →+* RootAlgebra (σ ∘ f) :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (mapRingHom σ)) (by
    intro P h
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    obtain ⟨Q,rfl⟩ := Ideal.mem_span_singleton.mp h
    change (nodes f univ * Q).map σ ∈ _
    rw [Polynomial.map_mul,nodes_map]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))

theorem pull_apply (f : ι → A) (σ : A →+* B) (P : Polynomial A) :
    pull f σ (Ideal.Quotient.mk _ P) = Ideal.Quotient.mk _ (P.map σ) := rfl

theorem natural (d : Distinct f) (σ : A →+* B) (x : RootAlgebra f) :
    split (distinct_map d σ) (pull f σ x) = σ ∘ split d x := by
  obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective x
  funext i
  rw [pull_apply,split_apply,Function.comp_apply,Function.comp_apply,split_apply,
    eval_map,eval₂_at_apply]

theorem marked_distinct [CharZero K] (e : FieldOfDefinition →+* K) (φ : K →+* A) :
    Distinct (φ ∘ parameters (point e)) := by
  apply distinct_map _ φ
  intro i j t
  exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ((parameter_inj (point_solves e) (opens e)).ne t))
end
end EPI.Incidence.Coble.BridgeProduct
