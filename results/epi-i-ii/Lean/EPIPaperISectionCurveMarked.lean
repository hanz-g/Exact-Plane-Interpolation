import EPIPaperISectionCurveUnique

/-! The homogeneous section pulled to the actual marked blowup is nonzero and its full Cartier divisor is known. -/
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

open EPI.ActualNormalConnecting
open EPI.Incidence.Marked hiding X
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open ProjectiveMarks BlowCenter BlowBase CentreCohomology
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalOriginalProperAmbientH0FatPointJets
open Hartogs
open TauCeti.AlgebraicGeometry.LineBundleClass
open EPI.Incidence.Coble.ProjCoordinates (graded)
attribute [local instance] MvPolynomial.gradedAlgebra Hartogs.over
variable {K : Type u} [Field K] {v : Ten → K × K} {a : Div} {f : Bridge.Bin K}

abbrev polynomialForm (d : ℕ) (f : Bridge.Bin K) : graded K 2 d :=
  ⟨ValuedArc.form d f,(MvPolynomial.mem_homogeneousSubmodule _ _).mpr (ValuedArc.form_degree d f)⟩

abbrev total (v : Ten → K × K) (d : ℕ) :=
  (InvertibleSheaf.pullback (down (coordsOf v))).obj (Oplus K 2 d)

abbrev equation (v : Ten → K × K) (d : ℕ) (f : Bridge.Bin K) :
    Γ((total v d).obj,⊤) := raised (coordsOf v) (polynomialForm d f)

theorem nonzero (e : Function.Injective v) (A : Actual v a f) :
    equation v a.1.toNat f ≠ 0 := by
  let F := polynomialForm a.1.toNat f
  have hf : F ≠ 0 := by
    intro h
    have c := ValuedArc.affine_form (mem_sections.mp A.mem).1
    have z : ValuedArc.form a.1.toNat f = 0 := congrArg Subtype.val h
    rw [z] at c
    exact A.nz (by simpa using c.symm)
  intro h
  apply hf
  apply (raised_bijective (separate e) _).injective
  change equation v _ f = _
  rw [h,raised,map_zero,map_zero]
  rfl

end
end EPI.Incidence.Coble.SectionCurve
