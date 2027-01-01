import EPISquareZeroParameter

/-! Construct a first-order thickening of the actual central fibre
from the two affine ideal equalities for the parameter. -/
namespace EPI.ExtRow.Thickening
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {X Y : Scheme.{u}} (i : Y ⟶ X) (ε : Γ(X, ⊤))

abbrev paramAt (U : X.Opens) : Γ(X,U) := X.presheaf.map U.leTop.op ε

theorem mul_section (U : X.Opens) (x : Γ(X,U)) :
    Scheme.Modules.Hom.app (globalSectionsSmul (line X) ε) U x = paramAt ε U * x := by
  rw [globalSectionsSmul_app]
  rfl

theorem reduction_section (U : X.Opens) (x : Γ(X,U)) :
    Scheme.Modules.Hom.app (quotient i) U x = i.app U x := by
  unfold quotient
  rw [pushforward_ε]
  rfl

theorem reduce_epi [IsClosedImmersion i] : Epi (quotient i) := by
  apply Scheme.Modules.Hom.epi_of_surjective_on_affineOpens
  intro U hU y
  obtain ⟨x,hx⟩ := i.app_surjective U hU y
  exact ⟨x,(reduction_section i U x).trans hx⟩

theorem affine_thickening [IsClosedImmersion i]
    (sq : ε * ε = 0) (hz : i.appTop ε = 0)
    (ann : ∀ (U : X.Opens), IsAffineOpen U → ∀ x : Γ(X,U), paramAt ε U * x = 0 →
      ∃ y : Γ(X,U), paramAt ε U * y = x)
    (ker : ∀ (U : X.Opens), IsAffineOpen U → ∀ x : Γ(X,U), i.app U x = 0 →
      ∃ y : Γ(X,U), paramAt ε U * y = x) :
    ∃ T : Thickening ε (central i), T.p = quotient i := by
  let m := globalSectionsSmul (line X) ε
  let p := quotient i
  have ep : Epi p := reduce_epi i
  have z : m ≫ m = 0 := by
    rw [show m = globalSectionsSmul (line X) ε from rfl,← globalSectionsSmul_mul,sq,globalSectionsSmul_zero]
  have w : m ≫ p = 0 := by
    unfold m
    rw [globalSectionsSmul_naturality]
    have e : globalSectionsSmul (central i) ε = 0 := by
      rw [central,← pushforward_map_globalSectionsSmul,hz,globalSectionsSmul_zero,Functor.map_zero]
    rw [e,Limits.comp_zero]
  have q : (ShortComplex.mk m p w).Exact := by
    refine (ShortComplex.mk m p w).exact_of_isBasis_sectionsFunctor X.isBasis_affineOpens ?_
    intro U hu
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    obtain ⟨y,hy⟩ := ker U hu x ((reduction_section i U x).symm.trans hx)
    exact ⟨y,(mul_section ε U y).trans hy⟩
  have e : (ShortComplex.mk m m z).Exact := by
    refine (ShortComplex.mk m m z).exact_of_isBasis_sectionsFunctor X.isBasis_affineOpens ?_
    intro U hu
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    obtain ⟨y,hy⟩ := ann U hu x ((mul_section ε U x).symm.trans hx)
    exact ⟨y,(mul_section ε U y).trans hy⟩
  obtain ⟨t,u,h,k⟩ := factor m p z w q e
  exact ⟨⟨t,p,u,h,k⟩,rfl⟩

end
end EPI.ExtRow.Thickening
