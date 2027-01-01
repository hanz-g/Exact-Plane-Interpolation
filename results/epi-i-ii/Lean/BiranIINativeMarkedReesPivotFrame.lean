import EPIThinProjTwistLocalFrame
import TauCeti.RingTheory.ReesAlgebra.Grading

/-! Only the literal native degree-one pivot frame on the original Rees
twisting module. The later transport to the actual line is a separate
generic map on fixed module objects. -/
namespace BiranII.NativeMarkedReesPivotFrame
open AlgebraicGeometry CategoryTheory reesAlgebra
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
private abbrev T {R : Type u} [CommRing R] (J : Ideal R) (n : ℕ) :=
  Proj.twistingSheaf (grade J) (n : ℤ)
abbrev nativeMarkedPivotOpen {R : Type u} [CommRing R] (J : Ideal R) {a : R} (ha : a ∈ J) :=
  Proj.basicOpen (grade J) (monomialDegreeOne ha)

def actual_native_marked_rees_twist_pivot_frame
    {R : Type u} [CommRing R] (J : Ideal R) {a : R} (ha : a ∈ J) (n : ℕ) :
    O (nativeMarkedPivotOpen J ha).toScheme ≅ (T J n).restrict (nativeMarkedPivotOpen J ha).ι :=
  Proj.twistingSheaf.epiThinChartIso (𝒜 := grade J) (n : ℤ)
    (monomialDegreeOne ha) (monomialDegreeOne_mem_grade ha)

end
end BiranII.NativeMarkedReesPivotFrame
