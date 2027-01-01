import EPIPaperIScalarPairCommonRoof
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine

/-! Carry the principal equation on a roof to an actual generator in the coordinate ring of the selected open. -/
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

variable {X Y Z : Scheme.{u}} {U V : X.Opens}
open EPI.Incidence.Coble.Copies (SpecOf)
open EPI.Incidence.Coble
variable {D : Scheme.{u}} {R : Type u} [CommRing R] (p : D ⟶ Y) (q : D ⟶ SpecOf R)
    (i : X ⟶ Y) (I : Y.IdealSheafData) {a : R}



theorem roof_generator (e : I.comap p = (Hypersurface.principal a).comap q)
    (A : X.affineOpens) (l : A.val.toScheme ⟶ D) (hl : l ≫ p = A.val.ι ≫ i) :
    ∃ s : Γ(X,A.val), (I.comap i).ideal A = Ideal.span {s} := by
  let _ : IsAffine A.val.toScheme := A.property
  have d := (comap_ι_eq_ofIdealTop (I.comap i) A).symm
  rw [← comap_comp,← hl,comap_comp,e,← comap_comp,Hypersurface.principal,
    BlowCenter.sheaf,comap_ofIdealTop] at d
  have ht := congrArg (fun J : A.val.toScheme.IdealSheafData => J.sections ⊤) d
  simp only [sections_ofIdealTop_top] at ht
  have h := congrArg (Ideal.map A.val.topIso.hom.hom) ht
  have c : A.val.topIso.hom.hom.comp A.val.topIso.inv.hom = RingHom.id Γ(X,A.val) := by
    ext
    exact A.val.topIso.inv_hom_id_apply _
  rw [Ideal.map_map,c,Ideal.map_id,Ideal.map_map,Ideal.map_map,Ideal.map_span,
    Set.image_singleton] at h
  exact ⟨_,h⟩

theorem roof_pair_generator [IsClosedImmersion i] [IsOpenImmersion p] [IsOpenImmersion q]
    (e : I.comap p = (Hypersurface.principal a).comap q)
    {x y : X} (hx : i x ∈ p.opensRange) (hy : i y ∈ p.opensRange)
    (xV : x ∈ V) (yV : y ∈ V) :
    ∃ A : X.affineOpens, A.val ≤ V ∧ x ∈ A.val ∧ y ∈ A.val ∧
      ∃ s : Γ(X,A.val), (I.comap i).ideal A = Ideal.span {s} := by
  obtain ⟨A,k,b,c,l,h⟩ := roof_pair p q i hx hy xV yV
  exact ⟨A,k,b,c,roof_generator p q i I e A l h⟩

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
