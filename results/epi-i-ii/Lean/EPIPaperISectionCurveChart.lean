import EPIPaperISectionCurvePrincipal

/-! Trivialize on all standard projective charts. -/
namespace EPI.Incidence.Coble.SectionCurve
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies (SpecOf)
open Scheme.IdealSheafData Scheme.Modules
open TauCeti.AlgebraicGeometry
open EPI.Incidence.Coble.Hypersurface (principal)
open EPI.Incidence.Coble.PlaneBase (ofRing)
universe u
variable {X Y : Scheme.{u}} {R S : Type u} [CommRing R] [CommRing S]

attribute [local instance] MvPolynomial.gradedAlgebra
open EPI.Incidence.Coble.ProjCoordinates (space graded lin inclusion dehom affineRead)
open AlgebraicGeometry.Proj.twistingSheaf
open MvPolynomial
variable {n d : ℕ}

abbrev patch (i : Fin (n+1)) := Proj.basicOpen (graded R n) (MvPolynomial.X i)
abbrev twist (R : Type u) [CommRing R] (n d : ℕ) := Proj.twistingSheaf (graded R n) (d : ℤ)
abbrev form (F : graded R n d) : Γ(twist R n d,⊤) :=
  Proj.toTwistingSheaf (graded R n) rfl ⊤ F

abbrev fraction (i : Fin (n+1)) (F : graded R n d) :=
  HomogeneousLocalization.Away.mk (graded R n) (lin R i) d F
    (by simpa only [smul_eq_mul,mul_one] using F.property)

theorem projection_test {Y : Scheme.{u}} (a : Y ⟶ space R n) (i : Fin (n+1))
    (k : ⊤ ≤ a ⁻¹ᵁ patch (R:=R) i) (F : graded R n d) :
    a.pullbackSections (twist R n d) ⊤ (form F) = 0 ↔
    a.appLE (patch i) ⊤ k (Proj.awayToSection (graded R n) (MvPolynomial.X i) (fraction i F)) = 0 := by
  let U := patch (R:=R) i
  let M := twist R n d
  let e := TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict (M:=M)
    (TauCeti.SheafOfModules.freePUnitIsoUnit _ ≪≫ chartIso (d : ℤ) _ (lin R i) U le_rfl)
  let b := chartGenerator (d : ℤ) _ (lin R i) U le_rfl
  have q (s : Γ(M,U)) : ∃ c : Γ(space R n,U), c • b = s := by
    obtain ⟨c,rfl⟩ := (chartSectionsLinearEquiv (d : ℤ) _ (lin R i) U le_rfl).surjective s
    exact ⟨c,(chartSectionsLinearEquiv_apply _ _ _ _ _ c).symm⟩
  exact frame_test (M:=M) (form F) e b q _
    (toTwistingSheaf_eq_smul_chartGenerator _ F (lin R i)) a k

end
end EPI.Incidence.Coble.SectionCurve
