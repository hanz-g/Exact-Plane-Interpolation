import EPIPaperICommonApplicationJetSupports

/-! A simultaneous unit relates all readings over an arbitrary affine test, including a nonreduced one. -/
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



theorem trait_restrict (i : V ⟶ U) (y : Γ(X,U)) :
    evalTrait P v (X.presheaf.map i.op y) = evalTrait P u y :=
  congrArg (fun z => (Scheme.ΓSpecIso (.of R)).hom z) (cut_before P v i u y)

theorem trait_unit {H : InvertibleSheaf X} (f : LineFrame H.obj U) (g : LineFrame H.obj V) :
    ∃ a : Rˣ, ∀ s, evalTrait P v (g.read s) = a.val * evalTrait P u (f.read s) := by
  let i : U ⊓ V ⟶ U := homOfLE inf_le_left
  let j : U ⊓ V ⟶ V := homOfLE inf_le_right
  have t : ⊤ ≤ P ⁻¹ᵁ (U ⊓ V) := fun _ h => ⟨u h,v h⟩
  obtain ⟨d,l⟩ := transitions f (g.restrict j) i
  refine ⟨(l.invertible.map (evalTrait P t)).unit,fun s => ?_⟩
  rw [← trait_restrict P v t j,← LineFrame.restrict_value,l.read,
    map_mul,trait_restrict P u t i]
  rfl

theorem trait_comp (q : X ⟶ Y) {W : Y.Opens} (h : ⊤ ≤ (P ≫ q) ⁻¹ᵁ W)
    (t : ⊤ ≤ P ⁻¹ᵁ (q ⁻¹ᵁ W)) (y : Γ(Y,W)) :
    evalTrait P t (q.app W y) = evalTrait (P ≫ q) h y := by
  change (Scheme.ΓSpecIso (.of R)).hom (atOpen P t (q.app W y)) = _
  rw [← q.appLE_eq_app (U:=W),at_comp P q t le_rfl h]
  rfl

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
