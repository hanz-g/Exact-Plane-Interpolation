import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-! Shared lemmas for the two interpolation papers. -/
noncomputable section
namespace EPI.NativeSectionNaturality
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

theorem restrict_comp {X : Scheme.{u}} (M : X.Modules) {U V W : X.Opens}
    (i : U ⟶ V) (j : V ⟶ W) (t : Γ(M,W)) :
    M.presheaf.map i.op (M.presheaf.map j.op t) = M.presheaf.map (i ≫ j).op t :=
  (ConcreteCategory.congr_hom (M.presheaf.map_comp j.op i.op) t).symm

theorem app_restrict {X : Scheme.{u}} {A B : X.Modules} (f : A ⟶ B)
    {V W : X.Opens} (j : V ⟶ W) (s : Γ(A,W)) :
    f.app V (A.presheaf.map j.op s) = B.presheaf.map j.op (f.app W s) :=
  ConcreteCategory.congr_hom (f.mapPresheaf.naturality j.op) s

theorem regular_top {X : Scheme.{u}} (V : X.Opens) {a : Γ(X,V)} (h : IsRegular a) :
    IsRegular (V.topIso.inv a) := by
  apply (Commute.isRegular_iff (fun r => mul_comm (V.topIso.inv a) r)).mpr
  intro r t he
  apply (ConcreteCategory.bijective_of_isIso V.topIso.hom).1
  apply h.left
  have hp := congrArg V.topIso.hom he
  simpa only [map_mul,V.topIso.inv_hom_id_apply] using hp

end EPI.NativeSectionNaturality
