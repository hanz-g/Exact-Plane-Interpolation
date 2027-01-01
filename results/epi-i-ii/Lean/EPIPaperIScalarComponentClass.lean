import EPIPaperIScalarComponentRatio

/-! Compute with differences of line bundles. Inverting a class now just exchanges the source and the target of both comparisons. -/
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

open EPI.Incidence.Coble.Copies (SpecOf)
open Branch Lift
variable {K : Type u} [Field K]
    {X Y Z : Scheme.{u}} {M N F G : X.Modules} {U V : X.Opens}
    {q : Y ⟶ X} {p : SpecOf K ⟶ Y}
    {i : (pullback q).obj M ≅ (pullback q).obj N}
    {f : LineFrame M U} {g : LineFrame N U} {r : K}
open TauCeti.AlgebraicGeometry.SheafOfModules (isInvertible)
variable {D : TwoEnds K X Y Z} {a b a' b' : Bool → K}
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_tensorProduct)
variable {H J : LineBundleClass X}



def TwoEnds.Transport (D : TwoEnds K X Y Z) (H : LineBundleClass X) (a b : Bool → K) : Prop :=
  ∃ M N : InvertibleSheaf X, LineBundleClass.mk M / LineBundleClass.mk N = H ∧ D.Read M.obj N.obj a b

theorem TwoEnds.Transport.nonzero (t : D.Transport H a b) (l : Bool) : a l ≠ 0 ∧ b l ≠ 0 := by
  obtain ⟨_,_,_,e⟩ := t
  exact e.nonzero l

theorem TwoEnds.Transport.inv (t : D.Transport H a b) : D.Transport H⁻¹ a⁻¹ b⁻¹ := by
  obtain ⟨M,N,rfl,w⟩ := t
  exact ⟨N,M,(inv_div _ _).symm,w.symm⟩

theorem TwoEnds.Transport.mul (t : D.Transport H a b) (u : D.Transport J a' b') :
    D.Transport (H*J) (a*a') (b*b') := by
  obtain ⟨M,N,rfl,h⟩ := t
  obtain ⟨F,G,rfl,k⟩ := u
  let P : InvertibleSheaf X := ⟨M.obj ⊗ F.obj,inferInstance⟩
  let Q : InvertibleSheaf X := ⟨N.obj ⊗ G.obj,inferInstance⟩
  refine ⟨P,Q,?_,h.mul k⟩
  have hp : LineBundleClass.mk (M.tensorProduct F) = LineBundleClass.mk P :=
    mk_eq_mk_iff.mpr ⟨M.tensorProductObjIso F⟩
  have hq : LineBundleClass.mk (N.tensorProduct G) = LineBundleClass.mk Q :=
    mk_eq_mk_iff.mpr ⟨N.tensorProductObjIso G⟩
  rw [← hp,← hq,mk_tensorProduct,mk_tensorProduct,div_mul_div_comm]

theorem TwoEnds.Transport.trivial (t : D.Transport 1 a b) :
    ∃ k : Kˣ, ∀ l, a l = k.val * b l := by
  obtain ⟨M,N,e,h⟩ := t
  obtain ⟨j⟩ := mk_eq_mk_iff.mp (div_eq_one.mp e)
  exact h.trivial j

theorem Along.refl (q : Y ⟶ X) (p : SpecOf K ⟶ Y) (f : LineFrame M ⊤) :
    Along q p (Iso.refl _) f f 1 := by
  have t : ⊤ ≤ p ⁻¹ᵁ (q ⁻¹ᵁ ⊤) := by rw [q.preimage_top,p.preimage_top]
  exact ⟨t,1,(one_smul _ _).symm,map_one _⟩

theorem TwoEnds.Transport.one (D : TwoEnds K X Y Z) :
    D.Transport 1 1 1 :=
  let O := InvertibleSheaf.trivial X
  let f := (unitFrame ⊤).via (InvertibleSheaf.trivialObjIsoUnit X).symm
  ⟨O,O,div_self' _, Iso.refl _,Iso.refl _,fun _ => ⟨⊤,f,f,
      Along.refl _ _ _,Along.refl _ _ _⟩⟩

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
