import EPIPaperICommonSymmetricAllClassLines
import EPIPaperICommonSymmetricAffinePolynomialCover
import EPIPaperICommonSymmetricAffineRationalOpens
import EPIPaperICommonSymmetricAffineMovingClass

/-! The dense moving-zero open in the ten dimensional extension space and simultaneous choices -/

namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
universe u v

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open scoped TensorProduct AlgebraicGeometry
variable {X : Scheme.{u}} {V W T : X.Modules}
variable {U O : X.Opens} {m : ℕ}

open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace
open CategoryTheory.Limits
open Branch Scheme.IdealSheafData IsLocalRing
variable {K : Type u} [Field K] [X.Over (Spec (.of K))] {J : X.IdealSheafData}
attribute [local instance] openAlgebra
open Filter
variable (P : J.IsEffectiveCartier)
open Hartogs
variable {Y : Scheme.{u}} (g : Y ⟶ X)
attribute [local instance] globalSectionsBaseModule
variable {B : Type u} [AddCommGroup B] [Module K B]
open Module
open EPI.NativeMatchedPoleFirstOrder
variable {M : InvertibleSheaf X}
  (R : EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) M.obj)
  (I : X.IdealSheafData) (o : Spec (.of K) ⟶ X)
open TauCeti.AlgebraicGeometry
attribute [local instance 2100] Field.toCommRing
open EPI.NativeProjectedClosedJet EPI.NativeClosedBundleSectionKernel
variable {A : X.Modules}
  (D : EPI.ExtRow A T) (b c : V ⟶ T)
open Lift (first)
open TauCeti.AlgebraicGeometry.Scheme.Modules

open EPI.ActualNormalConnecting
open EPI.ActualNormalConnecting.LineExtension
attribute [local instance] cohomologyBaseModule
variable (E : EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) T)
  (u v : M.obj ⟶ T)
open EPI.Incidence.Coble.CurveEuler
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
  (r : Spec (.of K) ⟶ X)
variable (p : Spec (.of K) ⟶ X)
open AffineParameters
variable {σ : Type}

section
/-! The original extension space has dimension ten by Euler characteristic -/
theorem ten_parameters (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (u : HasGenus (X ↘ Spec (.of K)) 2) (d : M.eulerDegree K = 9) :
    finrank K (Cohomology M.dual.obj 1) = 10 := by
  obtain ⟨m,n⟩ := u
  let _ : FiniteDimensional K (Cohomology (InvertibleSheaf.trivial X).obj 1) := m
  let _ : RelativeDimensionLE 1 (X ↘ Spec (.of K)) := relativeDimensionLE_of_smoothOfRelativeDimension 1 _
  let _ : FiniteDimensional K (Cohomology (InvertibleSheaf.trivial X).obj 0) :=
    Scheme.Modules.finite_cohomology_of_isProper K _ _
  have w := eulerCharBelow_trivial_eq_one_sub_genus K (s:=p) hp
  have e := w.trans (congrArg (fun i : ℕ => 1 - (i : ℤ)) n)
  have v : M.dual.eulerDegree K = -9 := by rw [InvertibleSheaf.eulerDegree_dual,d]
  have z : Subsingleton Γ(M.dual.obj,⊤) :=
    (subsingleton_iff_forall_eq 0).mpr fun t => by
      by_contra h
      have k := M.dual.eulerDegree_nonneg_of_ne_zero K t h
      omega
  rw [InvertibleSheaf.eulerDegree,e,eulerCharBelow_two,
    finrank_cohomology_zero_eq_finrank_globalSections,Module.finrank_zero_of_subsingleton] at v
  omega

theorem ten_basis (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (u : HasGenus (X ↘ Spec (.of K)) 2) (d : M.eulerDegree K = 9) :
    Nonempty ((Fin 10 → K) ≃ₗ[K] Cohomology M.dual.obj 1) := by
  let _ : FiniteDimensional K (Cohomology M.dual.obj 1) :=
    Scheme.Modules.finite_cohomology_of_isProper K _ _
  exact ⟨(Module.finBasisOfFinrankEq K _ (ten_parameters p hp u d)).equivFun.symm⟩
end

section
/-! Openness of the good moving-zero predicate in arbitrary affine linear coordinates -/
attribute [local instance 2100] AffineParameters.zariski

theorem movingClass.isOpen [IsAlgClosed K] [Infinite K] [Fintype σ]
    (h : o ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (g : HasGenus (X ↘ Spec (.of K)) 2) (d : M.eulerDegree K = 9)
    (x : Cohomology M.dual.obj 1)
    (E : (σ → K) →ₗ[K] Cohomology M.dual.obj 1) :
    IsOpen {t : σ → K | movingClass K M (p.ker^3) o.ker (x + E t)} := by
  classical
  apply AffineParameters.isOpen_iff.mpr
  intro a ha
  have k : movingClass K M (p.ker^3) o.ker (x + E a) := ha
  filter_upwards [movingClass.near o a p Finset.univ h hp g d k (fun i => E (Pi.single i 1))]
    with t m
  have b : ∑ i, (t i - a i) • Pi.single i (1 : K) = t - a := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  have e : E (t-a) = ∑ i, (t i - a i) • E (Pi.single i 1) := by
    rw [← b,map_sum]
    exact Finset.sum_congr rfl fun i _ => E.map_smul _ _
  rw [← e,map_sub,add_assoc,add_comm (E a),sub_add_cancel] at m
  exact m
end

section
/-! For general Q the rank and moving-zero conclusion holds on a dense open of the ten dimensional extension space -/
attribute [local instance 2100] AffineParameters.zariski

/-- This open refers to the direction supplied by the subline in the extension.
Every row representing a point of the open has the stated geometric properties. -/
structure GeneralExtension (K : Type u) [Field K] [X.Over (Spec (.of K))]
    (M : InvertibleSheaf X) (I : X.IdealSheafData) (o : Spec (.of K) ⟶ X) : Prop where
  dimension : finrank K (Cohomology M.dual.obj 1) = 10
  coordinates : Nonempty ((Fin 10 → K) ≃ₗ[K] Cohomology M.dual.obj 1)
  realizes : ∀ x, ∃ R : LineExtension.Rows M, poleRowClass M R = x
  good : ∀ E : (Fin 10 → K) ≃ₗ[K] Cohomology M.dual.obj 1,
    let U := {t : Fin 10 → K | movingClass K M I o.ker (E t)}
    IsOpen U ∧ U.Nonempty ∧ Dense U
  representative : ∀ R : LineExtension.Rows M,
    movingClass K M I o.ker (poleRowClass M R) ↔ MovingRow K M I o R

theorem extension_open [IsAlgClosed K] [CharZero K]
    (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (g : HasGenus (X ↘ Spec (.of K)) 2) (d : M.eulerDegree K = 9) :
    onCurveOpen K fun q => q (closedPoint K) ∉ p.ker.support ∧
      GeneralExtension K M (p.ker^3) q := by
  apply (general_rows p hp g d).transfer
  rintro q h ⟨n,⟨x,hx⟩,_⟩
  have w : q (closedPoint K) ≠ p (closedPoint K) := by
    intro r
    apply n
    rw [r]
    change p (closedPoint K) ∈ (p.ker.support : Set X)
    rw [Scheme.Hom.support_ker]
    exact subset_closure ⟨_,rfl⟩
  refine ⟨n,ten_parameters p hp g d,ten_basis p hp g d,?_,?_,?_⟩
  · obtain ⟨H,u⟩ := high_pole (M:=M) p hp g d
    intro y
    obtain ⟨b,z⟩ := presentation_surjects (M:=M) (poleRow H) u y
    exact ⟨(poleRow H).along b,z⟩
  · intro E U
    have i : IsOpen U := by
      simpa only [zero_add,LinearEquiv.coe_toLinearMap] using
        movingClass.isOpen q p h hp g d 0 E.toLinearMap
    have v : U.Nonempty := ⟨E.symm x, (show movingClass K M (p.ker^3) q.ker (E (E.symm x))
      from by rw [E.apply_symm_apply];exact hx)⟩
    exact ⟨i,v,AffineParameters.dense i v⟩
  · intro R
    exact ⟨movingClass.row (M:=M) R q p h hp g d w,
      fun k => ⟨R,rfl,k.toMovingAt⟩⟩
end

section
/-! Choose the row inside any finite list of nonempty open conditions on the extension class -/
attribute [local instance 2100] AffineParameters.zariski

omit [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))] in
theorem GeneralExtension.simultaneous [Infinite K] {ι : Type v}
    (g : GeneralExtension K M I o)
    (E : (Fin 10 → K) ≃ₗ[K] Cohomology M.dual.obj 1)
    (F : ι → Cohomology M.dual.obj 1 → Prop) (S : Finset ι)
    (h : ∀ i ∈ S, IsOpen {t | F i (E t)} ∧ ∃ x, F i x) :
    ∃ R : LineExtension.Rows M, MovingRow K M I o R ∧
      ∀ i ∈ S, F i (poleRowClass M R) := by
  have d (i : ι) (a : i ∈ S) : IsOpen {t | F i (E t)} ∧ {t | F i (E t)}.Nonempty := by
    obtain ⟨u,x,v⟩ := h i a
    exact ⟨u,E.symm x,show F i (E (E.symm x)) from by rwa [E.apply_symm_apply]⟩
  obtain ⟨m,n⟩ := AffineParameters.finite_meet _ S d
  obtain ⟨k,y,_⟩ := g.good E
  obtain ⟨t,r,s⟩ := AffineParameters.meet k m y n
  obtain ⟨R,v⟩ := g.realizes (E t)
  refine ⟨R,(g.representative _).mp ?_,?_⟩
  · rw [v];exact r
  · rw [v];exact s
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
