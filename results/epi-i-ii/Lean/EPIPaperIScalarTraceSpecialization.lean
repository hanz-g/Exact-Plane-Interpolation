import EPIPaperIScalarGenericPoleMark

/-! Evaluation at a rational trace above a trait section is base change of evaluation on the trait. No affineness of the open is required. -/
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
variable {R : Type u} [CommRing R] (β : R →+* K)
    (Q : Spec (.of R) ⟶ Y) (p : RationalSection K I)
    (eqn : p.x ≫ q = Spec.map (CommRingCat.ofHom β) ≫ Q)

def evalTrait {W : Y.Opens} (w : ⊤ ≤ Q ⁻¹ᵁ W) : Γ(Y,W) →+* R :=
  (Q.appLE W ⊤ w ≫ (Scheme.ΓSpecIso (.of R)).hom).hom

include eqn in
theorem trace_base {W : Y.Opens} (w : ⊤ ≤ Q ⁻¹ᵁ W)
    (u : (I.support : Set X) ⊆ (q ⁻¹ᵁ W : X.Opens)) (v : Γ(Y,W)) :
    p.residue u (q.app W v) = β (evalTrait Q w v) := by
  let f := Spec.map (CommRingCat.ofHom β)
  have e : ⊤ ≤ (p.x ≫ q) ⁻¹ᵁ W := p.full u
  have k : ⊤ ≤ (f ≫ Q) ⁻¹ᵁ W := eqn ▸ e
  have a : atOpen p.x (p.full u) (q.app W v) = f.appTop (atOpen Q w v) := by
    rw [← q.appLE_eq_app (U:=W),at_comp p.x q (p.full u) le_rfl e,
      at_same eqn e k,← at_comp f Q (show ⊤ ≤ f ⁻¹ᵁ ⊤ from le_top) w k]
    exact ConcreteCategory.congr_hom f.appLE_eq_app _
  exact (congrArg (fun s => (Scheme.ΓSpecIso (.of K)).hom s) a).trans
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom β)) _)

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
