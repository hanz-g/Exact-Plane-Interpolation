import EPIPaperIScalarCentredOnComponent

/-! Changing a local test ring commutes with evaluation. A factorization of the reduction through a component kills every member of its ideal. -/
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

open Branch Lift
variable {X Y : Scheme.{u}} {U V : X.Opens} {T : X.Modules}
    {R : Type u} [CommRing R] (P : Spec (.of R) ⟶ X)
    (u : ⊤ ≤ P ⁻¹ᵁ U) (v : ⊤ ≤ P ⁻¹ᵁ V)

variable {S : Type u} [CommRing S] (φ : R →+* S)
local notation "aφ" => Spec.map (CommRingCat.ofHom φ)



theorem trait_reduction (w : ⊤ ≤ (aφ ≫ P) ⁻¹ᵁ U) (s : Γ(X,U)) :
    φ (evalTrait P u s) = evalTrait (aφ ≫ P) w s := by
  have k : P.appLE U ⊤ u ≫ (Scheme.ΓSpecIso (.of R)).hom ≫ CommRingCat.ofHom φ =
      (aφ ≫ P).appLE U ⊤ w ≫ (Scheme.ΓSpecIso (.of S)).hom := by
    rw [← Scheme.ΓSpecIso_naturality,← Category.assoc]
    have d : (aφ).appTop = (aφ).appLE ⊤ ⊤ (aφ).preimage_top.ge := (aφ).appLE_eq_app.symm
    rw [d,Scheme.Hom.appLE_comp_appLE]
  exact ConcreteCategory.congr_hom k s

theorem reduction_kills (Q : Spec (.of S) ⟶ Y) (q : Y ⟶ X)
    (e : aφ ≫ P = Q ≫ q) {s : Γ(X,U)} (z : q.app U s = 0) :
    φ (evalTrait P u s) = 0 := by
  have h : ⊤ ≤ (aφ ≫ P) ⁻¹ᵁ U := by
    rw [Scheme.Hom.comp_preimage,top_unique u,Scheme.Hom.preimage_top]
  rw [trait_reduction P u φ h]
  generalize aφ ≫ P = b at h e ⊢
  subst b
  rw [← trait_comp Q q h h,z,map_zero]

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
