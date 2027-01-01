import BiranIINativeNoetherianAffineTildeAcyclic

namespace BiranII.NativeNoetherianAffineTildeAcyclic.Literal
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {R : CommRingCat.{u}} [IsNoetherianRing R]

theorem literal_actual_native_noetherian_tilde_top_Hprime_succ_zero
    (n : ℕ) (M : ModuleCat.{u} R) :
    Subsingleton (cohomologyOn (tilde M) (n+1) ⊤) :=
  BiranII.NativeNoetherianAffineTildeAcyclic.actual_native_noetherian_tilde_top_Hprime_succ_zero n M

theorem literal_actual_native_noetherian_tilde_cohomology_succ_zero
    (n : ℕ) (M : ModuleCat.{u} R) :
    Subsingleton (Cohomology (tilde M) (n+1)) :=
  BiranII.NativeNoetherianAffineTildeAcyclic.actual_native_noetherian_tilde_cohomology_succ_zero n M

theorem literal_actual_native_noetherian_spec_unit_succ_zero
    (n : ℕ) :
    Subsingleton (Cohomology (SheafOfModules.unit (Spec R).ringCatSheaf) (n+1)) :=
  BiranII.NativeNoetherianAffineTildeAcyclic.actual_native_noetherian_spec_unit_succ_zero (R := R) n

end
end BiranII.NativeNoetherianAffineTildeAcyclic.Literal
