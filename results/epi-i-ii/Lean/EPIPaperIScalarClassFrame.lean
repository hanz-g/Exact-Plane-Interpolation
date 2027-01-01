import EPIEllipticMarkedChartTestSections

/-! Change the representative of a line bundle class on the common chart. A product and one factor trivialized on the chart also give a frame of the quotient. -/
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
open EPI.Elliptic.MarkedChart
variable {H J : InvertibleSheaf X}

theorem LineFrame.via_read (g : LineFrame H.obj U) (j : H.obj ≅ J.obj) (s : Γ(H.obj,⊤)) :
    (g.via j).read (j.hom.app ⊤ s) = g.read s := by
  rw [LineFrame.read_eq,← Hom.naturality_apply,(g.read_eq s _).mp rfl]
  let k : Γ(H.obj,U) ≃ₗ[Γ(X,U)] Γ(J.obj,U) := ((sectionsFunctor U).mapIso j).toLinearEquiv
  exact _root_.map_smul k (g.read s) g.section₀

theorem LineAtlas.exchange (g : LineFrame H.obj c.domain) (f : LineFrame J.obj c.domain)
    (j : LineBundleClass.mk H = LineBundleClass.mk J) :
    ∃ t : PowerSeries K, IsUnit t ∧ ∀ x, ∃ y, c.expand f y = t * c.expand g x := by
  obtain ⟨k⟩ := LineBundleClass.mk_eq_mk_iff.mp j
  obtain ⟨a,h⟩ := ((g.via k).restrict (𝟙 c.domain)).ratio f
  refine ⟨c.t.taylor c.b a.val,a.isUnit.map _,fun x => ⟨k.hom.app ⊤ x,?_⟩⟩
  have z : (g.via k).transition f (𝟙 c.domain) a := h
  have e := z.read (k.hom.app ⊤ x)
  rw [op_id,CategoryTheory.Functor.map_id,LineFrame.via_read (H:=H) (J:=J)] at e
  change c.t.taylor c.b (f.read _) = _
  rw [e,map_mul]
  rfl

theorem quotient_frame {R : InvertibleSheaf X} (g : LineFrame H.obj U) (f : LineFrame J.obj U)
    (h : LineBundleClass.mk H * LineBundleClass.mk R = LineBundleClass.mk J) :
    Nonempty (LineFrame R.obj U) := by
  rw [mul_comm,← LineBundleClass.mk_tensorProduct] at h
  obtain ⟨k⟩ := LineBundleClass.mk_eq_mk_iff.mp h
  let t := f.via (k.symm ≪≫ R.tensorProductObjIso H)
  obtain ⟨s,hs⟩ := (twistFrame R.obj g).surjective t.section₀
  exact ⟨g.untwist t s hs⟩

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
