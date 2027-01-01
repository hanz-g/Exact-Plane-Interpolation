import EPISquareRestriction

/-! A comparison isomorphism and its action on sections over a commutative square. -/
namespace EPI.Incidence.Coble.Hartogs
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
variable {U V X Y : Scheme.{u}}
  {j : X ⟶ Y} {k : U ⟶ V} {g : V ⟶ Y} {c : U ⟶ X}


variable {N : Y.Modules} {T : V.Modules}
    (h : k ≫ g = c ≫ j) (a : (pullback g).obj N ≅ T)

def exchange :
    (pullback c).obj ((pullback j).obj N) ≅ (pullback k).obj T :=
  (pullbackComp c j).app N ≪≫ ((pullbackCongr h).app N).symm ≪≫
    ((pullbackComp k g).app N).symm ≪≫ (pullback k).mapIso a

theorem exchange_app (r : Γ(N,⊤)) :
    (exchange h a).hom.app ⊤
      (c.pullbackSections ((pullback j).obj N) ⊤ (j.pullbackSections N ⊤ r)) =
    k.pullbackSections T ⊤ (a.hom.app ⊤ (g.pullbackSections N ⊤ r)) := by
  exact restricted h a.hom r

end
end EPI.Incidence.Coble.Hartogs
