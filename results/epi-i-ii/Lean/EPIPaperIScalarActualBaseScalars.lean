import EPIPaperIScalarOriginalPoleModel

/-! Both the section and the generic fibre use the same six scalars from the total scheme. -/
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
variable (π : Y ⟶ Spec (.of R)) {W : Y.Opens}

def openCoeff (W : Y.Opens) : R →+* Γ(Y,W) :=
  (Y.presheaf.map W.leTop.op).hom.comp ((Scheme.ΓSpecIso (.of R)).inv ≫ π.appTop).hom

theorem section_coeff (h : Q ≫ π = 𝟙 _) (w : ⊤ ≤ Q ⁻¹ᵁ W) (r : R) :
    evalTrait Q w (openCoeff π W r) = r := by
  have e : Y.presheaf.map W.leTop.op ≫ Q.appLE W ⊤ w = Q.appTop :=
    (Q.map_appLE w W.leTop.op).trans (Q.appLE_eq_app (U:=⊤))
  change (Scheme.ΓSpecIso (.of R)).hom (Q.appLE W ⊤ w
    (Y.presheaf.map W.leTop.op (π.appTop ((Scheme.ΓSpecIso (.of R)).inv r)))) = r
  have k : π.appTop ≫ Q.appTop = 𝟙 _ := by rw [← Scheme.Hom.comp_appTop,h]; rfl
  have t := ConcreteCategory.congr_hom e (π.appTop ((Scheme.ΓSpecIso (.of R)).inv r))
  exact (congrArg (fun s => (Scheme.ΓSpecIso (.of R)).hom s)
    (t.trans (ConcreteCategory.congr_hom k _))).trans
      (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of R)).inv_hom_id r)

theorem fibre_coeff (h : q ≫ π = (X ↘ Spec (.of K)) ≫ Spec.map (CommRingCat.ofHom β))
    (W : Y.Opens) (r : R) :
    q.app W (openCoeff π W r) = algebraMap K Γ(X,q ⁻¹ᵁ W) (β r) := by
  have e : q.appTop (π.appTop ((Scheme.ΓSpecIso (.of R)).inv r)) =
      baseRingToGlobalSections K X (β r) := by
    rw [← CommRingCat.comp_apply,← Scheme.Hom.comp_appTop,h,Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply,baseRingToGlobalSections_apply]
    exact congrArg _ (ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom β)).symm r)
  change q.app W (Y.presheaf.map W.leTop.op (π.appTop ((Scheme.ΓSpecIso (.of R)).inv r))) =
    X.presheaf.map (q ⁻¹ᵁ W).leTop.op (baseRingToGlobalSections K X (β r))
  rw [← e]
  exact ConcreteCategory.congr_hom (q.naturality W.leTop.op) _

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
