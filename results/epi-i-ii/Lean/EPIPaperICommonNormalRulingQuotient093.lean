import EPIPaperICommonNormalOldRestriction093

/-! Paper I, Section 2. The tautological invertible quotient on the exceptional scheme. -/

namespace EPI.Incidence.Coble.NormalPencil
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open EPIPaperI.OriginalBinaryHomTwistedSections
open EPI.ActualNormalConnecting
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {K : Type u} [Field K] {X Y Z : Scheme.{u}}

section
/-! The tautological quotient of the actual conormal on the exceptional component. -/
variable (g : Y ⟶ X) (u : Z ⟶ Y)
  (a : Z ⟶ g.ker.blowup) (w : u ≫ g = a ≫ g.ker.blowupToBase)

/-- The universal invertible quotient on the actual exceptional divisor,
written on any matching square. No choice of generators is involved. -/
def exceptionalQuotient :
    (Scheme.Modules.pullback u).obj ((Scheme.Modules.pullback g).obj g.ker.sheaf) ⟶
      (Scheme.Modules.pullback a).obj (excMinus g.ker).obj :=
  (pullbackComp u g).hom.app _ ≫ (pullbackCongr w).hom.app _ ≫
    (pullbackComp a g.ker.blowupToBase).inv.app _ ≫
    (Scheme.Modules.pullback a).map (g.ker.pullbackSheafHom g.ker.blowupToBase)

theorem exceptional_surjective : Epi (exceptionalQuotient g u a w) := by
  let b := g.ker.blowupToBase
  let F := Scheme.Modules.pullback a
  let e := (pullbackComp u g).app g.ker.sheaf ≪≫ (pullbackCongr w).app g.ker.sheaf ≪≫
    (pullbackComp a b).symm.app g.ker.sheaf
  have t : Epi (F.map (g.ker.pullbackSheafHom b)) := by infer_instance
  exact inferInstanceAs (Epi (e.hom ≫ F.map (g.ker.pullbackSheafHom b)))
end

section
/-! After parametrization, the tautological quotient comes from two copies of the same line. -/
variable (g : Y ⟶ X) (u : Z ⟶ Y)
  (a : Z ⟶ g.ker.blowup) (w : u ≫ g = a ≫ g.ker.blowupToBase)

def twoPulls {T : Scheme.{u}} (e : T ≅ Y) (u : Z ⟶ Y) (M : Y.Modules) (L : T.Modules)
    (b : (Scheme.Modules.pullback e.hom).obj M ≅ L ⊞ L) :
    (Scheme.Modules.pullback u).obj M ≅
      (Scheme.Modules.pullback (u ≫ e.inv)).obj L ⊞ (Scheme.Modules.pullback (u ≫ e.inv)).obj L := by
  let p := u ≫ e.inv
  let F := Scheme.Modules.pullback p
  let : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBinaryCoproducts F
  have h : u = p ≫ e.hom := by rw [show p = u ≫ e.inv from rfl,Category.assoc,e.inv_hom_id,Category.comp_id]
  exact (pullbackCongr h).app M ≪≫ (pullbackComp p e.hom).symm.app M ≪≫ F.mapIso b ≪≫
    F.mapBiprod L L

include w in
theorem exceptional_pair {T : Scheme.{u}} (e : T ≅ Y) (L : T.Modules)
    (b : (Scheme.Modules.pullback e.hom).obj ((Scheme.Modules.pullback g).obj g.ker.sheaf) ≅ L ⊞ L) :
    let H := (Scheme.Modules.pullback (u ≫ e.inv)).obj L
    ∃ f : H ⊞ H ⟶ (Scheme.Modules.pullback a).obj (excMinus g.ker).obj, Epi f := by
  have := exceptional_surjective g u a w
  exact ⟨(twoPulls e u _ L b).inv ≫ exceptionalQuotient g u a w,by infer_instance⟩
end

end
end EPI.Incidence.Coble.NormalPencil
