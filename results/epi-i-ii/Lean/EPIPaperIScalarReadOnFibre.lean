import EPIPaperIScalarLocalGenerators
import EPIPaperICommonGermPointRestriction

/-! The actual residue on the geometric fibre is the composite evaluation of the field point on the total curve. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace
open TauCeti Hartogs Scheme.IdealSheafData
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open EPI.Elliptic EPI.Elliptic.Scalar
open scoped AlgebraicGeometry
universe u
variable {X : Scheme.{u}} {m : ℕ} {M L P : InvertibleSheaf X}
    {K : Type u} [Field K] [X.Over (Spec (.of K))]
    {I : X.IdealSheafData} (c : LineAtlas K I P M L)
attribute [local instance] openAlgebra

variable {U : X.Opens} {T : X.Modules} {r : ℕ}

open EPI.Elliptic.ProductTest EPI.Elliptic.TateLine
open scoped Pointwise
variable {i j x d N : ℕ} {S : Type*} [Field S] [Algebra K S]
open TauCeti.AlgebraicGeometry.LineBundleClass (mk)
open Module
open EPI.Elliptic.MarkedCubic
variable {E H J : InvertibleSheaf X}
open TauCeti.AlgebraicGeometry
open EPI.NativeConormalRatio
variable {Y : Scheme.{u}} (q : X ⟶ Y) (M₀ : InvertibleSheaf Y)
    (z : Γ(M₀.obj,⊤))
    (a : Γ((M₀.objTensorPow 2).obj,⊤)) (d : Γ((M₀.objTensorPow 3).obj,⊤))
variable (i : (pullback q).obj (M₀.objTensorPow 3).obj ≅ (powerLine M 3).obj)
open Branch Lift
variable (j : (pullback q).obj M₀.obj ≅ M.obj)
    (O : Copies.SpecOf K ⟶ X) (b : O ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    [IsSeparated (X ↘ Spec (.of K))]

theorem read_on_fibre {W : Y.Opens} (h : ⊤ ≤ (O ≫ q) ⁻¹ᵁ W) (w : Γ(Y,W)) :
    let p : RationalSection K O.ker := ⟨O,b,rfl⟩
    let r : (O.ker.support : Set X) ⊆ q ⁻¹ᵁ W :=
      p.contains (w := IsLocalRing.closedPoint K) (h (Opens.mem_top _))
    p.residue r (q.app W w) =
      (Scheme.ΓSpecIso (.of K)).hom ((O ≫ q).appLE W ⊤ h w) := by
  let h' : ⊤ ≤ O ⁻¹ᵁ (q ⁻¹ᵁ W) := h
  change (Scheme.ΓSpecIso (.of K)).hom (atOpen O h' (q.app W w)) = _
  rw [← q.appLE_eq_app (U:=W)]
  exact congrArg (fun v => (Scheme.ΓSpecIso (.of K)).hom v)
    (at_comp O q h' le_rfl h w)

theorem nonzero_pullVia {A : Y.Modules} [SheafOfModules.isInvertible Y A]
    (v : Γ(A,⊤)) (i : (pullback q).obj A ≅ T)
    [Nontrivial Γ(X,q ⁻¹ᵁ A.nonvanishingLocus v)] : pullVia q i v ≠ 0 := by
  let e := onGenerator v (le_refl (A.nonvanishingLocus v))
  have r := e.via_preimage_read q i v
  rw [show e.read v = 1 from onGenerator_read v _,map_one] at r
  intro u
  rw [u] at r
  simp [LineFrame.read] at r

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
