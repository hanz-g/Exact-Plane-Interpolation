import EPIPaperICommonLiftTensorFrame
import EPIPaperICommonSymmetricFrameIso
import EPIEllipticScalarDiagonalChange

/-! The change of local generators on tensor products is the product of the two transition functions. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open scoped AlgebraicGeometry
universe u
variable {X : Scheme.{u}} {V W T D : X.Modules} {U O : X.Opens} {m : ℕ}
variable {M L P : InvertibleSheaf X}


def LineFrame.transition (e : LineFrame V U) (e' : LineFrame V O) (f : O ⟶ U)
    (a : Γ(X,O)) : Prop := (e.restrict f).section₀ = a • e'.section₀

variable {e : LineFrame V U} {e' : LineFrame V O} {f : O ⟶ U} {a b : Γ(X,O)}

theorem LineFrame.transition.via (h : e.transition e' f a) (i : V ≅ W) :
    (e.via i).transition (e'.via i) f a := by
  change W.presheaf.map f.op (i.hom.app U e.section₀) = a • i.hom.app O e'.section₀
  rw [← Hom.naturality_apply]
  change i.hom.app O (e.restrict f).section₀ = _
  rw [show (e.restrict f).section₀ = _ from h]
  exact ((sectionsFunctor O).map i.hom).hom.map_smul a _

theorem LineFrame.transition.mul {d : LineFrame W U} {d' : LineFrame W O}
    (h : e.transition e' f a) (k : d.transition d' f b) :
    (Lift.together e d).transition (Lift.together e' d') f (a*b) := by
  unfold transition LineFrame.restrict Lift.together
  dsimp only
  rw [map_tmulRight]
  change tmulRight V (L:=W) (U:=O) (d.restrict f).section₀ (e.restrict f).section₀ = _
  rw [show (e.restrict f).section₀ = _ from h,show (d.restrict f).section₀ = _ from k,
    _root_.map_smul,tmulRight_smul,mul_smul]

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
