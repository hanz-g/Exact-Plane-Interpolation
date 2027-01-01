import EPIPaperIScalarCubicFrameRelation

/-! On an integral curve a homogeneous cubic identity in one frame on any nonempty open holds in every frame around the Taylor centre. -/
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
variable {O V : X.Opens} {δ : Fin 6 → K}
variable {v : Fin 3 → Γ(H.obj,⊤)}

theorem LineFrame.Cubic.reflect [IsIntegral X] (f : LineFrame H.obj U)
    (i : O ⟶ U) [Nonempty O] (h : (f.restrict i).Cubic v δ) : f.Cubic v δ := by
  unfold Cubic at h ⊢
  apply map_injective_of_isIntegral X i
  have k : (X.presheaf.map i.op).hom ∘ (algebraMap K Γ(X,U) ∘ δ) =
      (algebraMap K Γ(X,O) ∘ δ) := funext fun j => restrict_scalar i (δ j)
  rw [map_raw,k,map_zero]
  simpa only [LineFrame.restrict_value] using h

theorem LineFrame.Cubic.dense [IsIntegral X] {p : LineFrame H.obj U} (h : p.Cubic v δ)
    (u : (U : Set X).Nonempty) (f : LineFrame H.obj V) (w : (V : Set X).Nonempty) :
    f.Cubic v δ := by
  obtain ⟨x,hx⟩ := (U.isOpen.dense u).inter_open_nonempty V V.isOpen w
  let i : V ⊓ U ⟶ V := homOfLE inf_le_left
  let j : V ⊓ U ⟶ U := homOfLE inf_le_right
  have : Nonempty (V ⊓ U : X.Opens) := ⟨⟨x,hx⟩⟩
  exact LineFrame.Cubic.reflect f i (h.change _ j)

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
