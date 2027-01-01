import EPIDirectionLinear

/-! A direction with prescribed total space, before forgetting the model. -/
namespace EPI.ExtRow
open AlgebraicGeometry CategoryTheory Thickening
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
variable {X Y Z : Scheme.{u}} {i : Z ⟶ X}

structure OnModel (i : Z ⟶ X) (Y : Scheme.{u}) (ε : Γ(Y,⊤)) where
  f : Y ⟶ X
  j : Z ⟶ Y
  comp : j ≫ f = i
  closed : IsClosedImmersion j
  T : Thickening ε (central j)
  hp : T.p = quotient j

variable {ε : Γ(Y,⊤)}

abbrev OnModel.direction (P : OnModel i Y ε) : Direction i :=
  ⟨Y,P.f,P.j,P.comp,ε,P.T,P.hp⟩

theorem OnModel.isClosed (P : OnModel i Y ε) : IsClosedImmersion P.direction.j :=
  P.closed

end
end EPI.ExtRow
