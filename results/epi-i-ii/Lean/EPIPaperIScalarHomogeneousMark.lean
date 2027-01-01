import EPIPaperIScalarPointMarkedFibre

/-! The three homogeneous coordinates may be read in a single frame over any trait neighbourhood, even when the special point lies outside the affine chart. -/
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
variable [IsSeparated (X ↘ Spec (.of K))]
    {W : Y.Opens} (w : ⊤ ≤ Q ⁻¹ᵁ W) {A : Y.Modules}
    (e : LineFrame A W) (j₀ : (pullback q).obj A ≅ H.obj)

def traitValue (s : Γ(A,⊤)) : R := evalTrait Q w (e.read s)

include eqn in
theorem trace_value (s : Γ(A,⊤)) :
    p.residue (section_chart q β Q p eqn w)
      (((e.onPreimage q).via j₀).read (pullVia q j₀ s)) = β (traitValue Q w e s) := by
  rw [LineFrame.via_preimage_read]
  exact trace_base q β Q p eqn w _ _

include eqn in
theorem read_over_trait {n : Mark K} (v : Fin 3 → Γ(A,⊤))
    (h : MarkValues n (β (traitValue Q w e (v 0))) (β (traitValue Q w e (v 1)))
      (β (traitValue Q w e (v 2)))) :
    ReadsMark p (section_chart q β Q p eqn w) ((e.onPreimage q).via j₀)
      (pullVia q j₀ ∘ v) n := by
  unfold ReadsMark
  simp only [Function.comp_apply,trace_value q β Q p eqn w e j₀]
  exact h

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
