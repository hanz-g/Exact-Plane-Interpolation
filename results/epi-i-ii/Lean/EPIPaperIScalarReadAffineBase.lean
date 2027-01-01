import EPIPaperIScalarReadCentredEntries

/-! Scalar evaluation along any affine point over a fixed ring map, without a residue-field assumption. -/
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



theorem trait_coeff {S : Type u} [CommRing S] (q : X ⟶ Spec (.of S)) (φ : S →+* R)
    (h : P ≫ q = Spec.map (CommRingCat.ofHom φ)) (s : S) :
    evalTrait P u (openCoeff q U s) = φ s := by
  have e : X.presheaf.map U.leTop.op ≫ P.appLE U ⊤ u = P.appTop :=
    (P.map_appLE u U.leTop.op).trans (P.appLE_eq_app (U:=⊤))
  have g : (Scheme.ΓSpecIso (.of S)).inv ≫ q.appTop ≫ X.presheaf.map U.leTop.op ≫
      P.appLE U ⊤ u ≫ (Scheme.ΓSpecIso (.of R)).hom = CommRingCat.ofHom φ := by
    rw [← Category.assoc (X.presheaf.map U.leTop.op),e,← Category.assoc q.appTop,
      ← Scheme.Hom.comp_appTop,h,← Category.assoc,← Scheme.ΓSpecIso_inv_naturality,
      Category.assoc,Iso.inv_hom_id,Category.comp_id]
  exact ConcreteCategory.congr_hom g s

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
