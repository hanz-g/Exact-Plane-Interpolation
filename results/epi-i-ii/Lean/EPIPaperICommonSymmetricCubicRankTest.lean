import EPIPaperICommonSymmetricLinearDeterminant
import EPIPaperICommonSymmetricClassBoundaryLinear

/-! One homogeneous cubic detects exactly the four rank conditions, with at most three bad scalar values -/

/-! A square linear family has at most its size many bad scalars along a line through a good point -/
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

variable {A B C D : Type u} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup C] [AddCommGroup D] [Module K A] [Module K B] [Module K C] [Module K D]
open Module


namespace AffineParameters

theorem pencil_bound {n : ℕ}
    (b : Basis (Fin n) K A) (c : Basis (Fin n) K B)
    (F : C →ₗ[K] A →ₗ[K] B) (x y : C) (h : Function.Injective (F x)) :
    ∃ D : Finset K, D.card ≤ n ∧ ∀ t : K, Function.Injective (F (x + t • y)) ↔ t ∉ D := by
  classical
  let L := (LinearMap.toMatrix b c).toLinearMap.comp F
  let A := L y
  let B := L x
  let G : Matrix (Fin n) (Fin n) K[X] :=
    (Polynomial.X : K[X]) • A.map (Polynomial.C : K →+* K[X]) + B.map (Polynomial.C : K →+* K[X])
  have e (t : K) : G.map (Polynomial.evalRingHom t) = L (x + t • y) := by
    rw [map_add,L.map_smul,add_comm]
    ext i j
    simp [G,A,B]
    exact mul_comm _ _
  have j (t : K) : Function.Injective (F (x + t • y)) ↔ G.det.eval t ≠ 0 := by
    have k : G.det.eval t = (L (x + t • y)).det := by
      change Polynomial.evalRingHom t G.det = _
      rw [RingHom.map_det]
      exact congrArg Matrix.det (e t)
    rw [k]
    exact nonsingular b c _
  have z : G.det ≠ 0 := by
    intro m
    exact ((j 0).mp (by rwa [zero_smul,add_zero])) (by rw [m,Polynomial.eval_zero])
  refine ⟨G.det.roots.toFinset,?_,?_⟩
  · have l : G.det.natDegree ≤ n := by
      simpa only [Fintype.card_fin] using Polynomial.natDegree_det_X_add_C_le A B
    exact G.det.roots.toFinset_card_le.trans ((Polynomial.card_roots' _).trans l)
  intro t
  rw [j,Multiset.mem_toFinset,Polynomial.mem_roots z]
  exact Iff.rfl
end AffineParameters

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame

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
open EPI.Incidence.Coble.CurveEuler
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
  (p : Spec (.of K) ⟶ X)

section
/-! A single linear family of three by three maps, independent of the choice of representative -/
attribute [local instance 2150] Module.Free.of_divisionRing in
theorem linear_rank_model (h : o ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (u : HasGenus (X ↘ Spec (.of K)) 2) (d : M.eulerDegree K = 9)
    (n : o (closedPoint K) ≠ p (closedPoint K)) :
    let A := Γ((M.obj ⊗ (o.ker^2).sheaf) ⊗ (p.ker^3).sheaf,⊤)
    let B := Cohomology ((𝟙_ X.Modules) ⊗ (o.ker^2).sheaf) 1
    ∃ (_ : Basis (Fin 3) K A) (_ : Basis (Fin 3) K B)
      (L : Cohomology M.dual.obj 1 →ₗ[K] A →ₗ[K] B),
      ∀ S : LineExtension.Rows M, movingZeroRanks K (p.ker^3) o.ker S.p ↔
        Function.Injective (L (poleRowClass M S)) := by
  intro A B
  obtain ⟨H,x,y,z⟩ := three_by_three o p h hp u d n
  obtain ⟨U,w⟩ := high_pole (M:=M) p hp u d
  let _ : Module.Finite K A := Module.finite_of_finrank_pos (by
    change 0 < finrank K Γ((M.obj ⊗ (o.ker^2).sheaf) ⊗ (p.ker^3).sheaf,⊤)
    rw [x];decide)
  let _ : Module.Finite K B := Module.finite_of_finrank_pos (by
    change 0 < finrank K (Cohomology ((𝟙_ X.Modules) ⊗ (o.ker^2).sheaf) 1)
    rw [y];decide)
  let b := finBasisOfFinrankEq K A x
  let c := finBasisOfFinrankEq K B y
  obtain ⟨L,zL⟩ := exists_classLinear K M (p.ker^3) H (poleRow U) w
  refine ⟨b,c,L,?_⟩
  intro S
  rw [zL,classTest_value (M:=M) (K:=K) H S (p.ker ^ 3)]
  exact z S
end

section
/-! One homogeneous cubic for the four ranks and at most three bad scalars through any good class -/
theorem cubic_rank_test (h : o ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (u : HasGenus (X ↘ Spec (.of K)) 2) (d : M.eulerDegree K = 9)
    (n : o (closedPoint K) ≠ p (closedPoint K))
    (E : (Fin 10 → K) ≃ₗ[K] Cohomology M.dual.obj 1) :
    ∃ f : MvPolynomial (Fin 10) K, f.IsHomogeneous 3 ∧
      ∀ S : LineExtension.Rows M, movingZeroRanks K (p.ker^3) o.ker S.p ↔
        MvPolynomial.eval (E.symm (poleRowClass M S)) f ≠ 0 := by
  obtain ⟨b,c,L,z⟩ := linear_rank_model o p h hp u d n
  obtain ⟨f,g,q⟩ := AffineParameters.determinant b c (L.comp E.toLinearMap)
  refine ⟨f,g,?_⟩
  intro S
  have k := q (E.symm (poleRowClass M S))
  change Function.Injective (L (E (E.symm (poleRowClass M S)))) ↔ _ at k
  rw [E.apply_symm_apply] at k
  exact (z S).trans k

theorem at_most_three (h : o ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (u : HasGenus (X ↘ Spec (.of K)) 2) (d : M.eulerDegree K = 9)
    (n : o (closedPoint K) ≠ p (closedPoint K))
    (k : movingZeroRanks K (p.ker^3) o.ker R.p) (y : Cohomology M.dual.obj 1) :
    ∃ D : Finset K, D.card ≤ 3 ∧
      ∀ t : K, ∀ S : LineExtension.Rows M, poleRowClass M S = poleRowClass M R + t • y →
        (movingZeroRanks K (p.ker^3) o.ker S.p ↔ t ∉ D) := by
  obtain ⟨b,c,L,z⟩ := linear_rank_model o p h hp u d n
  obtain ⟨D,m,g⟩ := AffineParameters.pencil_bound b c L (poleRowClass M R) y ((z R).mp k)
  refine ⟨D,m,?_⟩
  intro t S e
  rw [z S,e]
  exact g t
end

section
/-! At general Q, failure of the four ranks cuts out an actual cubic hypersurface in any coordinates -/
theorem nonzero_cubic (h : o ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (u : HasGenus (X ↘ Spec (.of K)) 2) (d : M.eulerDegree K = 9)
    (n : o (closedPoint K) ≠ p (closedPoint K))
    (k : GeneralExtension K M (p.ker^3) o)
    (E : (Fin 10 → K) ≃ₗ[K] Cohomology M.dual.obj 1) :
    ∃ f : MvPolynomial (Fin 10) K, f ≠ 0 ∧ f.IsHomogeneous 3 ∧ f.totalDegree = 3 ∧
      ∀ S : LineExtension.Rows M, movingZeroRanks K (p.ker^3) o.ker S.p ↔
        MvPolynomial.eval (E.symm (poleRowClass M S)) f ≠ 0 := by
  obtain ⟨f,m,g⟩ := cubic_rank_test o p h hp u d n E
  obtain ⟨t,z⟩ := (k.good E).2.1
  obtain ⟨R,_,e⟩ := z
  have y : f ≠ 0 := fun b => ((g R).mp e.ranks) (by rw [b,map_zero])
  exact ⟨f,y,m,m.totalDegree y,g⟩

theorem general_cubic [CharZero K] [IsAlgClosed K]
    (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (u : HasGenus (X ↘ Spec (.of K)) 2) (d : M.eulerDegree K = 9) :
    onCurveOpen K fun q => GeneralExtension K M (p.ker^3) q ∧
      ∀ E : (Fin 10 → K) ≃ₗ[K] Cohomology M.dual.obj 1,
        ∃ f : MvPolynomial (Fin 10) K, f ≠ 0 ∧ f.IsHomogeneous 3 ∧ f.totalDegree = 3 ∧
        ∀ S : LineExtension.Rows M, movingZeroRanks K (p.ker^3) q.ker S.p ↔
          MvPolynomial.eval (E.symm (poleRowClass M S)) f ≠ 0 := by
  apply (extension_open p hp u d).transfer
  rintro q h ⟨n,k⟩
  refine ⟨k, nonzero_cubic q p h hp u d ?_ k⟩
  intro w
  apply n
  rw [w]
  change p (closedPoint K) ∈ (p.ker.support : Set X)
  rw [Scheme.Hom.support_ker]
  exact subset_closure ⟨_,rfl⟩
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
