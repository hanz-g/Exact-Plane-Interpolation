import EPIEllipticJetCost
import EPIPaperICommonSlowProjection

/-! On one affine chart containing the trace the cost estimate applies to global symmetric powers. -/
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
variable {X : Scheme.{u}} {D V W T : X.Modules}
variable {U O : X.Opens} {m : ℕ}

open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace

variable {M L : InvertibleSheaf X} {j : 𝟙_ X.Modules ⟶ V} {π : V ⟶ M.obj} {z : j ≫ π = 0}

variable {K S : Type u} [Field K] [Field S] [Algebra K S] [X.Over (Spec (.of K))]
  [V.IsQuasicoherent] {I : X.IdealSheafData} {u₀ : ℕ → ℕ}
attribute [local instance] openAlgebra


open Module EPI.Elliptic
variable (K)
def rowValue (B : Chart j π L.obj) (m : ℕ) (i : Fin (m+1)) :
    Γ(symPow V m ⊗ L.obj,⊤) →ₗ[K] Γ(X,B.domain) where
  toFun x := coords B.affine B.pair B.twist x i
  map_add' := by intro x y; simp only [coords,map_add,Pi.add_apply]
  map_smul' := by
    intro r x
    change coords _ _ _ (baseRingToGlobalSections K X r • x) i = _
    rw [coords_smul]
    rfl

theorem chart_cost [IsProper (X ↘ Spec (.of K))]
    (a₀ : (ShortComplex.mk j π z).ShortExact)
    (B : Chart j π L.obj) (p : (I.support : Set X) ⊆ B.domain)
    (q : SimpleIdeal K (I.ideal ⟨B.domain,B.affine⟩)) (d : Monotone u₀) (m : ℕ) :
    finrank K Γ(symPow V m ⊗ L.obj,⊤) ≤ finrank K (sections K j π I u₀ m L.obj) +
      ∑ i : Fin (m+1), u₀ i := by
  have := finite_globals (K:=K) a₀ L m
  apply q.cost (rowValue K B m) (fun i => u₀ i.val)
  intro x h
  exact (one_chart a₀ B.affine B.good B.twist I p d x).mpr h

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
