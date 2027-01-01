import EPIExtensionFirstOrder
import EPIUnitQuotientPullback
import TauCeti.AlgebraicGeometry.Modules.GlobalSections

/-! The forgotten lift of the coefficient is invisible precisely on the
zero scheme of the section. We do not assume flat base change. -/
namespace EPI.ExtRow
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {X Y : Scheme.{u}} {A U : X.Modules}

def scalar (ε : Γ(X, ⊤)) : 𝟭 X.Modules ⟶ 𝟭 X.Modules where
  app M := M.globalSectionsSmul ε
  naturality _ _ f := (globalSectionsSmul_naturality f ε).symm

theorem scalar_zero (ε : Γ(X, ⊤)) (g : Y ⟶ X) (h : g.appTop ε = 0)
    (V : X.Modules) : (pullback g).map ((scalar ε).app V) = 0 := by
  change (pullback g).map (globalSectionsSmul V ε) = 0
  rw [pullback_map_globalSectionsSmul,h,globalSectionsSmul_zero]

structure Thickening (ε : Γ(X, ⊤)) (U : X.Modules) where
  i : U ⟶ line X
  p : line X ⟶ U
  w : i ≫ p = 0
  short : (ShortComplex.mk i p w).ShortExact
  parameter : globalSectionsSmul (line X) ε = p ≫ i

namespace Thickening
variable {ε : Γ(X, ⊤)} (T : Thickening ε U)
  (D : ExtRow A A) (hD : globalSectionsSmul D.E ε = D.p ≫ D.i)
  (b : U ⟶ A) (g : Y ⟶ X) (hg : g.appTop ε = 0)

def row : ExtRow U U := ⟨line X,T.i,T.p,T.w,T.short⟩

include hg in
theorem coefficient : IsIso ((pullback g).map T.p) :=
  iso_base T.row (scalar ε) T.parameter (pullback g) (scalar_zero ε g hg)

include hD hg in
theorem iff_zero :
    IsIso ((pullback g).map (D.forgetLift T.row b)) ↔ (pullback g).map b = 0 :=
  iso_forget_iff D T.row b (scalar ε) hD T.parameter (pullback g) (scalar_zero ε g hg)
    (pull_mono (D.along (T.p ≫ b)) g)

include T hD hg in
theorem restriction (h : (pullback g).map b = 0) :
    ((D.along b).sc.map (pullback g)).ShortExact := by
  have hi : IsIso ((pullback g).map (D.forgetLift T.row b)) := (T.iff_zero D hD b g hg).mpr h
  have hm : Mono ((pullback g).map (D.along (T.p ≫ b)).i) := pull_mono (D.along (T.p ≫ b)) g
  have hh : Mono ((pullback g).map (D.into (T.row.p ≫ b))) := hm
  have he : (pullback g).map (D.along b).i =
      (pullback g).map (D.into (T.row.p ≫ b)) ≫ (pullback g).map (D.forgetLift T.row b) := by
    exact (congrArg (pullback g).map (D.forget_i T.row b).symm).trans
      ((pullback g).map_comp (D.into (T.row.p ≫ b)) (D.forgetLift T.row b))
  have hcomp : Mono ((pullback g).map (D.into (T.row.p ≫ b)) ≫
      (pullback g).map (D.forgetLift T.row b)) := inferInstance
  exact (D.along b).map_short_of_mono (pullback g) (he.symm ▸ hcomp)

end Thickening
end
end EPI.ExtRow
