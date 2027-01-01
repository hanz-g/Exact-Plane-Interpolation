import EPIPaperICommonPullbackSections

/-! On a square-zero thickening the change of a lifted equation is the image of the coefficient of the parameter, with the given quotient map. -/
namespace EPI.Incidence.Coble.TwoWeights.Lift
noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
universe u
variable {X : Scheme.{u}} {A B : X.Modules} (D : ExtRow A A) (b : B ⟶ A) {U : X.Opens}


variable {ε : Γ(X,⊤)} (p : globalSectionsSmul D.E ε = D.p ≫ D.i)
include p

theorem coefficient (n : Γ(D.E,U)) (z : Γ(X,U)) :
    D.i.app U (z • D.p.app U n) = X.presheaf.map U.leTop.op ε • z • n := by
  have h : D.i.app U (D.p.app U n) = X.presheaf.map U.leTop.op ε • n :=
    congrArg (fun f => (f : D.E ⟶ D.E).app U n) p.symm
  exact (_root_.map_smul ((sectionsFunctor U).map D.i).hom z (D.p.app U n)).trans
    ((congrArg (z • ·) h).trans (smul_comm z (show Γ(X,U) from X.presheaf.map U.leTop.op ε) n))

theorem of_parameter {s t : Γ((D.along b).E,U)} (n : Γ(D.E,U)) (z : Γ(X,U))
    (h : (first D b).app U s = (first D b).app U t + X.presheaf.map U.leTop.op ε • z • n)
    (k : (D.along b).p.app U s = (D.along b).p.app U t) :
    s = t + z • (D.along b).i.app U (D.p.app U n) := by
  have e := h.trans (congrArg ((first D b).app U t + ·) (coefficient D p n z).symm)
  exact (change D b _ e k).trans (congrArg (t + ·)
    (_root_.map_smul ((sectionsFunctor U).map (D.along b).i).hom z (D.p.app U n)))

end
end EPI.Incidence.Coble.TwoWeights.Lift
