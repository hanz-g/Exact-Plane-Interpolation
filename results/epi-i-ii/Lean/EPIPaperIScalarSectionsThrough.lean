import EPIEllipticTateLineMarkedHyperplane

/-! A hyperplane through a degree-one divisor consists of sections factoring through its defining section. Factorization is required in every simultaneous trivialization. -/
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
open TauCeti.AlgebraicGeometry.LineBundleClass (mk)
variable {E : InvertibleSheaf X}

def ThroughSection (E H : InvertibleSheaf X) (s : Γ(E.obj,⊤)) (z : Γ(H.obj,⊤)) : Prop :=
  ∃ (J : InvertibleSheaf X) (j : (E.tensorProduct J).obj ≅ H.obj)
    (x : Γ(J.obj,⊤)) (y : Γ((E.tensorProduct J).obj,⊤)), z = j.hom.app ⊤ y ∧
    ∀ A : Coincident E J, (A.p.mulLine A.l).read y = A.p.read s * A.l.read x

theorem LineAtlas.through_unit (f : LineFrame H.obj c.domain) (b : LineFrame E.obj c.domain)
    (g : LineFrame J.obj c.domain) (j : (E.tensorProduct J).obj ≅ H.obj) :
    ∃ t : PowerSeries K, IsUnit t ∧ ∀ (s : Γ(E.obj,⊤)) (x : Γ(J.obj,⊤))
      (y : Γ((E.tensorProduct J).obj,⊤)),
      (∀ A : Coincident E J, (A.p.mulLine A.l).read y = A.p.read s * A.l.read x) →
      c.expand f (j.hom.app ⊤ y) = t * (c.expand b s * c.expand g x) := by
  let v := LineFrame.mulLine (M:=E) (L:=J) b g
  obtain ⟨a,k⟩ := ((v.via j).restrict (𝟙 c.domain)).ratio f
  refine ⟨c.t.taylor c.b a.val,a.isUnit.map _,fun s x y u => ?_⟩
  have z : (v.via j).transition f (𝟙 c.domain) a := k
  have e := z.read (j.hom.app ⊤ y)
  rw [op_id,CategoryTheory.Functor.map_id,LineFrame.via_read (H:=E.tensorProduct J) (J:=H)] at e
  have q : v.read y = b.read s * g.read x := u ⟨_,b,g⟩
  change c.t.taylor c.b (f.read _) = _
  rw [e,q,map_mul (c.t.taylor c.b)]
  exact congrArg (fun x => c.t.taylor c.b a.val * x) (map_mul (c.t.taylor c.b) (b.read s) (g.read x))


theorem LineAtlas.through_read (f : LineFrame H.obj c.domain) (b : LineFrame E.obj c.domain)
    (g : LineFrame J.obj c.domain) (h : LineBundleClass.mk E * LineBundleClass.mk J = LineBundleClass.mk H) (s : Γ(E.obj,⊤)) :
    ∃ t : PowerSeries K, IsUnit t ∧ ∀ x : Γ(J.obj,⊤), ∃ z : Γ(H.obj,⊤),
      ThroughSection E H s z ∧ c.expand f z = t * (c.expand b s * c.expand g x) := by
  rw [← LineBundleClass.mk_tensorProduct] at h
  obtain ⟨j⟩ := LineBundleClass.mk_eq_mk_iff.mp h
  obtain ⟨t,h₀,h₁⟩ := c.through_unit (E:=E) (J:=J) (H:=H) f b g j
  refine ⟨t,h₀,fun x => ?_⟩
  obtain ⟨y,u⟩ := tensor_global (H:=E) (J:=J) s x
  exact ⟨j.hom.app ⊤ y,⟨J,j,x,y,rfl,u⟩,h₁ s x y u⟩

theorem LineAtlas.through_mark (f : LineFrame H.obj c.domain) (b : LineFrame E.obj c.domain)
    {s : Γ(E.obj,⊤)} {z : Γ(H.obj,⊤)} (w : ThroughSection E H s z) :
    c.expand b s ∣ c.expand f z := by
  obtain ⟨J,j,x,y,rfl,w⟩ := w
  have l := LineBundleClass.mk_eq_mk_iff.mpr (show Nonempty ((E.tensorProduct J).obj ≅ H.obj) from ⟨j⟩)
  rw [LineBundleClass.mk_tensorProduct] at l
  obtain ⟨g⟩ := quotient_frame (H:=E) (J:=H) (R:=J) b f l
  obtain ⟨t,_,r⟩ := c.through_unit (E:=E) (J:=J) (H:=H) f b g j
  rw [r s x y w]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
