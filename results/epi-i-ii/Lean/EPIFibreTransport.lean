import EPISquareRestriction

/-! Transport central data once, independently of whether the given section extends. -/
namespace EPI.Incidence.Coble.Hartogs
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
variable {U V X Y : Scheme.{u}}
  {j : X ⟶ Y} {k : U ⟶ V} {g : V ⟶ Y} {c : U ⟶ X}


def Compared (j : X ⟶ Y) {N : Y.Modules} (s : Γ((pullback j).obj N,⊤))
    (k : U ⟶ V) (T : V.Modules) (t : Γ((pullback k).obj T,⊤)) : Prop :=
  ∃ (c : U ⟶ X) (g : V ⟶ Y) (h : k ≫ g = c ≫ j)
    (b : (pullback g).obj N ⟶ T), restrictAlong h b s = t

theorem Compared.extend {N : Y.Modules} {s : Γ((pullback j).obj N,⊤)}
    {T : V.Modules} {t : Γ((pullback k).obj T,⊤)}
    (p : Compared j s k T t) (hs : ∃ r : Γ(N,⊤), j.pullbackSections N ⊤ r = s) :
    ∃ z : Γ(T,⊤), k.pullbackSections T ⊤ z = t := by
  obtain ⟨r,rfl⟩ := hs
  obtain ⟨c,g,h,b,rfl⟩ := p
  exact ⟨_,(restricted h b r).symm⟩

end
end EPI.Incidence.Coble.Hartogs
