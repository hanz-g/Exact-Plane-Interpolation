import EPIPullVanishing
import TauCeti.AlgebraicGeometry.IdealSheaf.TensorSequence

/-! Test the natural inclusion of a twist by an ideal on any
scheme mapping into its zero locus. No flatness or choice of generators. -/
namespace EPI.Incidence.Coble.Hartogs
open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
variable {X Y : Scheme.{u}} (M : X.Modules) (I : X.IdealSheafData)

def includeIdeal : M ⊗ I.sheaf ⟶ M := M ◁ I.sheafι ≫ (ρ_ M).hom

theorem include_unit :
    includeIdeal M I ≫ (pullbackPushforwardAdjunction I.subschemeι).unit.app M = 0 := by
  rw [includeIdeal,← I.tensorPushforwardSubschemeHom_unit,Category.assoc,
    Iso.hom_inv_id_assoc,← Category.assoc]
  have q : M ◁ I.sheafι ≫ M ◁ I.toPushforwardSubscheme = 0 := by
    refine ((tensorLeft M).map_comp I.sheafι I.toPushforwardSubscheme).symm.trans ?_
    rw [I.sheafι_toPushforwardSubscheme,Functor.map_zero]
  rw [q,Limits.zero_comp]

theorem include_zero (s : Γ(M ⊗ I.sheaf,⊤)) :
    I.subschemeι.pullbackSections M ⊤ ((includeIdeal M I).app ⊤ s) = 0 :=
  congrArg (fun f : M ⊗ I.sheaf ⟶ _ => f.app ⊤ s) (include_unit M I)

theorem ideal_test (l : Y ⟶ X) (h : I ≤ l.ker) (s : Γ(M ⊗ I.sheaf,⊤)) :
    l.pullbackSections M ⊤ ((includeIdeal M I).app ⊤ s) = 0 := by
  have k := I.ker_subschemeι.le.trans h
  let r := IsClosedImmersion.lift I.subschemeι l k
  apply (comp_zero r I.subschemeι (IsClosedImmersion.lift_fac _ _ k) M _).mp
  rw [include_zero]
  exact (r.pullbackSections _ ⊤).map_zero

end
end EPI.Incidence.Coble.Hartogs
