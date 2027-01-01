import EPIPaperICommonSymmetricCofinal
import EPIPaperICommonLiftParameter
import EPIConormalFirstOrderRow

/-! Local frames and multiplication by the dual generator. The inverse of the tensor operation on sections does not require choosing any scalar units. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open EPI.ActualNormalConnecting EPI.ActualNormalConnecting.LineExtension
open scoped AlgebraicGeometry
universe u
variable {X : Scheme.{u}} {V L F : X.Modules} {U O : X.Opens}

def LineFrame.via (e : LineFrame V U) (f : V ≅ L) : LineFrame L U where
  section₀ := f.hom.app U e.section₀
  frame := by
    intro Z i
    let g : Γ(V,Z) ≃ₗ[Γ(X,Z)] Γ(L,Z) := ((sectionsFunctor Z).mapIso f).toLinearEquiv
    convert g.bijective.comp (e.frame Z i) using 1
    funext a
    change a • L.presheaf.map i.op (f.hom.app U e.section₀) =
      g (a • V.presheaf.map i.op e.section₀)
    rw [← Hom.naturality_apply,_root_.map_smul]
    rfl

def LineFrame.untwist (e : LineFrame L U) (t : LineFrame (V ⊗ L) U)
    (s : Γ(V,U)) (h : tmulRight V (U:=U) (L:=L) e.section₀ s = t.section₀) :
    LineFrame V U where
  section₀ := s
  frame := by
    intro Z i
    let g := twistFrame V (e.restrict i)
    apply (g.bijective.of_comp_iff' _).mp
    convert t.frame Z i using 1
    funext a
    change g (a • V.presheaf.map i.op s) = a • (V ⊗ L).presheaf.map i.op t.section₀
    rw [_root_.map_smul,← h,map_tmulRight]
    rfl

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
