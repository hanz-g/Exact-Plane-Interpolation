import BiranIIOriginalOrdinaryPlaneAttachingDefects
import BiranIIDefects
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! One actual original inner component, before forming any dependent
family of section spaces. The three signed numbers are the literal native
lower H0, upper H1, and cokernel of the actual attaching restriction, all
over the same original ground map. This avoids elaborating a large family
of dependent native quotient module instances at once. The second theorem
is the exact reverse maximum identity of printed (3.1), using the already
verified defect_formula. -/
namespace BiranII.NativeOriginalInnerSignedCost
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.OriginalOrdinaryPlaneAttachingDefects
open BiranII.NativeClosedLineDiagram BiranII.NativePushforwardGlobalSectionsCokernel
open Module LinearMap
open scoped AlgebraicGeometry BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u w

def nativeOriginalInnerBeta (k : Type u) [Field k] {B : Scheme.{u}}
    (rB : B ⟶ Spec (CommRingCat.of k)) (Lminus : B.Modules) : ℤ :=
  let _ : B.Over (Spec (CommRingCat.of k)) := ⟨rB⟩
  finrank k Γ(Lminus,⊤)

def nativeOriginalInnerGamma (k : Type u) [Field k] {B : Scheme.{u}}
    (rB : B ⟶ Spec (CommRingCat.of k)) (L : B.Modules) : ℤ :=
  let _ : B.Over (Spec (CommRingCat.of k)) := ⟨rB⟩
  finrank k (Cohomology L 1)

def nativeOriginalInnerTraceCost (k : Type u) [Field k] {B : Scheme.{u}}
    (rB : B ⟶ Spec (CommRingCat.of k)) (D : B.IdealSheafData)
    (L : B.Modules) : ℤ :=
  let _ : B.Over (Spec (CommRingCat.of k)) := ⟨rB⟩
  let res := nativeActualGroundSectionsMap k (nativePushPullLineUnit D.subschemeι L)
  finrank k (Γ(nativePushPullLine D.subschemeι L,⊤) ⧸ range res)

theorem actual_native_original_inner_trace_signed_cost
    (k : Type u) [Field k] [Infinite k] {B E : Scheme.{u}}
    (rB : B ⟶ Spec (CommRingCat.of k)) (b : B ⟶ E)
    (wP : E ⟶ Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k))
    (D : B.IdealSheafData) (L Lminus : B.Modules)
    {ν : Type w} [Fintype ν] (m : ν → k × k) (n : ν → ℕ) (d : ℕ)
    (hOrd : OrdinaryCanonicalAttachingDefects k rB b wP D L Lminus
      (Finset.univ : Finset ν) m n d) :
    nativeOriginalInnerTraceCost k rB D L =
      (jetLength n : ℤ) - tri d + nativeOriginalInnerBeta k rB Lminus -
        nativeOriginalInnerGamma k rB L := by
  have hT : jetLength (fun a : (Finset.univ : Finset ν) => n a.val) =
      jetLength n := by
    unfold jetLength
    exact Finset.sum_coe_sort (Finset.univ : Finset ν) (fun a : ν => tri (n a))
  have hh := hOrd.2.2.2.2.2.2.2
  change nativeOriginalInnerTraceCost k rB D L =
      (jetLength (fun a : (Finset.univ : Finset ν) => n a.val) : ℤ) -
        tri d + nativeOriginalInnerBeta k rB Lminus - nativeOriginalInnerGamma k rB L at hh
  rw [hT] at hh
  exact hh

theorem actual_original_signed_defect_maximum_iff_corner
    {I : Type w} [Fintype I] [DecidableEq I]
    (H : Finset I → ℤ) (a β γ c : I → ℤ) (bnd : ℤ)
    (hC : ∀ i, c i = a i + β i - γ i) :
    maximumAt (defects H a β γ) bnd ↔
      maximumAt (corner H c) (bnd - ∑ i, β i) := by
  constructor
  · rintro ⟨hBound,J,hEq⟩
    constructor
    · intro S
      have h := hBound S
      rw [defect_formula H hC] at h
      omega
    · refine ⟨J,?_⟩
      rw [defect_formula H hC] at hEq
      omega
  · rintro ⟨hBound,J,hEq⟩
    constructor
    · intro S
      rw [defect_formula H hC]
      have h := hBound S
      omega
    · refine ⟨J,?_⟩
      rw [defect_formula H hC]
      omega

end
end BiranII.NativeOriginalInnerSignedCost
