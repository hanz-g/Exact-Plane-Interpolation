import EPIFibreTransport

/-! Compare sections with a specified equation after restricting and applying the
inclusion of the twist. The equation need not vanish to any order off the central fibre. -/
namespace EPI.Incidence.Coble.Hartogs
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
variable {U V X Y : Scheme.{u}}
  {j : X ⟶ Y} {k : U ⟶ V} {g : V ⟶ Y} {c : U ⟶ X}


def Match (j : X ⟶ Y) {N : Y.Modules} (s : Γ((pullback j).obj N,⊤))
    (k : U ⟶ V) {T M : V.Modules} (b : T ⟶ M) (r : Γ(M,⊤)) : Prop :=
  ∃ t : Γ((pullback k).obj T,⊤), Compared j s k T t ∧
    ((pullback k).map b).app ⊤ t = k.pullbackSections M ⊤ r

theorem Match.extend {N : Y.Modules} {s : Γ((pullback j).obj N,⊤)}
    {T M : V.Modules} {b : T ⟶ M} {r : Γ(M,⊤)}
    (p : Match j s k b r) (hs : ∃ a : Γ(N,⊤), j.pullbackSections N ⊤ a = s) :
    ∃ z : Γ(T,⊤), ((pullback k).map b).app ⊤
      (k.pullbackSections T ⊤ z) = k.pullbackSections M ⊤ r := by
  obtain ⟨t,u,h⟩ := p
  obtain ⟨z,rfl⟩ := u.extend hs
  exact ⟨z,h⟩

end
end EPI.Incidence.Coble.Hartogs
