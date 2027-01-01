import EPIPaperICommonSymmetricPullFrame

/-! The coefficient line of a first-order row, read in the ambient frame after pullback, is the dual of the quotient. -/
namespace EPI.Incidence.Coble.TwoWeights.Lift
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open EPI.ActualNormalConnecting EPI.ActualNormalConnecting.LineExtension
open scoped AlgebraicGeometry
universe u
open BinaryFrame EPI.ExtRow
variable {X Y : Scheme.{u}} {U : X.Opens} {O : Y.Opens} {A B : X.Modules}
  (D : ExtRow A A) (b : B ⟶ A) (g : Y ⟶ X) (h : O ≤ g ⁻¹ᵁ U)


variable {ε : Γ(X,⊤)} (p : globalSectionsSmul D.E ε = D.p ≫ D.i)
  (hg : g.appTop ε = 0) (L : InvertibleSheaf Y)
  (r : (pullback g).obj A ≅ L.obj.dual)


def toDual : (pullback g).obj A ≅ L.dual.obj :=
  r ≪≫ (eqToIso (InvertibleSheaf.dual_obj L)).symm

def baseIso : (pullback g).obj D.E ≅ (pullback g).obj A := by
  have : IsIso ((pullback g).map D.p) :=
    iso_base D (scalar ε) p (pullback g) (scalar_zero ε g hg)
  exact asIso ((pullback g).map D.p)

def generator (n : LineFrame D.E U) : LineFrame L.dual.obj O :=
  (n.over g h).via (baseIso D g p hg ≪≫ toDual g L r)

theorem generator_read (n : LineFrame D.E U) :
    (generator D g h p hg L r n).section₀ = (toDual g L r).hom.app O
      (g.pullbackSectionsLE A U O h (D.p.app U n.section₀)) := by
  exact congrArg ((toDual g L r).hom.app O)
    (g.pullbackSectionsLE_naturality D.E U O h D.p n.section₀)

end
end EPI.Incidence.Coble.TwoWeights.Lift
