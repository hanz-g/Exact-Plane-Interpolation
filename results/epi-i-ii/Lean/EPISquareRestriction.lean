import EPIPullVanishing

/-! Transport a restricted section along a commutative square and a morphism
of the pulled back modules. This does not require an isomorphism of families. -/
namespace EPI.Incidence.Coble.Hartogs
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
variable {U V X Y : Scheme.{u}}
  {j : X ⟶ Y} {k : U ⟶ V} {g : V ⟶ Y} {c : U ⟶ X}

def restrictAlong (h : k ≫ g = c ≫ j) {N : Y.Modules} {T : V.Modules}
    (a : (pullback g).obj N ⟶ T) (s : Γ((pullback j).obj N,⊤)) :
    Γ((pullback k).obj T,⊤) :=
  ((pullback k).map a).app ⊤ (((pullbackComp k g).inv.app N).app ⊤
    (((pullbackCongr h).inv.app N).app ⊤
      (((pullbackComp c j).hom.app N).app ⊤
        (c.pullbackSections ((pullback j).obj N) ⊤ s))))

theorem restricted (h : k ≫ g = c ≫ j) {N : Y.Modules} {T : V.Modules}
    (a : (pullback g).obj N ⟶ T) (r : Γ(N,⊤)) :
    restrictAlong h a (j.pullbackSections N ⊤ r) =
    k.pullbackSections T ⊤ (a.app ⊤ (g.pullbackSections N ⊤ r)) := by
  refine (congrArg (fun z => ((pullback k).map a).app ⊤ z) ?_).trans
    (k.pullbackSections_naturality _ ⊤ a _)
  refine (congrArg (fun z => ((pullbackComp k g).inv.app N).app ⊤
    (((pullbackCongr h).inv.app N).app ⊤ z)) ?_).trans
    (g.pullbackSections_comp_of_eq N k h r)
  refine (congrArg (fun z => ((pullbackComp c j).hom.app N).app ⊤ z)
    (j.pullbackSections_comp N ⊤ c r).symm).trans ?_
  exact congrArg (fun l : (pullback (c ≫ j)).obj N ⟶ (pullback (c ≫ j)).obj N =>
    l.app ⊤ ((c ≫ j).pullbackSections N ⊤ r)) (((pullbackComp c j).app N).inv_hom_id)

end
end EPI.Incidence.Coble.Hartogs
