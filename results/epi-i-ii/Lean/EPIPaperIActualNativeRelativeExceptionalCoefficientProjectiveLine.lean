import TauCeti.AlgebraicGeometry.Blowup.CenterFiber
import TauCeti.AlgebraicGeometry.Blowup.TwistingSheaf

/-! The actual coefficient extension arrow of the native projective line
along a ring equivalence, with the native pullback square and the twisting
sheaf comparison. Kept as a separate rigid type boundary so the application
to the original marked window quotient does not unfold its whole ring. -/
namespace EPI.Incidence.Coble.RelativeExceptional
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev G (S : Type u) [CommRing S] :=
  TauCeti.SymmetricAlgebra.homogeneousSubmodule S (Fin 2 → S)
variable {A B : Type u} [CommRing A] [CommRing B] (ρ : A ≃+* B)

def nativeRelativeExceptionalCoefficientArrow : projectiveLine B ⟶ projectiveLine A :=
  let _ : Algebra A B := ρ.toRingHom.toAlgebra
  projectiveLine.baseChangeProjection A B

theorem actual_native_relative_exceptional_coefficient_square :
    IsPullback (nativeRelativeExceptionalCoefficientArrow ρ)
      (projectiveLine B ↘ Spec (.of B))
      (projectiveLine A ↘ Spec (.of A))
      (Spec.map (CommRingCat.ofHom ρ.toRingHom)) := by
  let _ : Algebra A B := ρ.toRingHom.toAlgebra
  exact projectiveLine.isPullback_baseChangeProjection A B

def nativeRelativeExceptionalCoefficientTwistingIso (n : ℤ) :
    (Scheme.Modules.pullback (nativeRelativeExceptionalCoefficientArrow ρ)).obj
      (Proj.twistingSheaf (G A) n) ≅ Proj.twistingSheaf (G B) n := by
  let _ : Algebra A B := ρ.toRingHom.toAlgebra
  exact (Scheme.Modules.pullbackCongr (projectiveLine.baseChangeProjection_eq_map A B)).app _ ≪≫
    Proj.pullbackTwistingSheafIso (projectiveLine.coefficientMap A B)
      (projectiveLine.coefficientMap_irrelevant A B) (projectiveLine.coord A)
      (projectiveLine.coord_mem A) (projectiveLine.iSup_basicOpen_coord_eq_top A) n

end
end EPI.Incidence.Coble.RelativeExceptional
