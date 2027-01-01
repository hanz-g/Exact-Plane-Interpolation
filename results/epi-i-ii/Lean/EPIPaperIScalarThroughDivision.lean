import EPIPaperIScalarPrimitiveModel

/-! A through-section is divisible in any common pair of local frames. Hence a single residue calculation detects all lines through the mark. -/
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

theorem ThroughSection.read_dvd (f : LineFrame H.obj U) (b : LineFrame E.obj U)
    {s : Γ(E.obj,⊤)} {z : Γ(H.obj,⊤)} (w : ThroughSection E H s z) :
    b.read s ∣ f.read z := by
  obtain ⟨J,j,x,y,rfl,w⟩ := w
  have l := LineBundleClass.mk_eq_mk_iff.mpr
    (show Nonempty ((E.tensorProduct J).obj ≅ H.obj) from ⟨j⟩)
  rw [LineBundleClass.mk_tensorProduct] at l
  obtain ⟨g⟩ := quotient_frame (H:=E) (J:=H) (R:=J) b f l
  let v := LineFrame.mulLine (M:=E) (L:=J) b g
  obtain ⟨a,k⟩ := ((v.via j).restrict (𝟙 U)).ratio f
  have e : (v.via j).transition f (𝟙 U) a := k
  have r' := e.read (j.hom.app ⊤ y)
  rw [op_id,CategoryTheory.Functor.map_id,LineFrame.via_read (H:=E.tensorProduct J) (J:=H)] at r'
  have h : v.read y = b.read s * g.read x := w ⟨_,b,g⟩
  rw [r',h]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

theorem ThroughSection.at_zero (f : LineFrame H.obj U) (b : LineFrame E.obj U)
    {s : Γ(E.obj,⊤)} {z : Γ(H.obj,⊤)} (w : ThroughSection E H s z)
    {R : Type*} [CommRing R] (ρ : Γ(X,U) →+* R) (h : ρ (b.read s) = 0) :
    ρ (f.read z) = 0 := by
  have e := map_dvd ρ (w.read_dvd f b)
  rwa [h,zero_dvd_iff] at e

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
