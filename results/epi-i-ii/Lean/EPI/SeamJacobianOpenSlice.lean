import EPI.SeamJacobianOpenLocal

/-! The standard open in the actual coordinate ring obtained by inverting a partial derivative. -/
namespace EPI.Incidence.Coble.JacobianOpen
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open TauCeti.MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
open EPI.Incidence.Coble.Hypersurface EPI.Incidence.Coble.ExceptionalLine
open EPI.Incidence.Coble.Copies (SpecOf)
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.Incidence.Coble.BlowCenter (sheaf pull_spec)
open EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.RelativeCurve
variable {K : Type u} [Field K] {R : Type u} [CommRing R]
variable {X Y Z B : Scheme.{u}}
abbrev CoordinateRing (F : Bin K) := Bin K ⧸ Ideal.span {F}

def cut (F : Bin K) : SpecOf (CoordinateRing F) ⟶ SpecOf (Bin K) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {F})))

instance cut_closed (F : Bin K) : IsClosedImmersion (JacobianOpen.cut F) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

theorem cut_ideal (F : Bin K) : principal F = (JacobianOpen.cut F).ker :=
  quotient_ker _

def derivative (F : Bin K) (i : Fin 2) : CoordinateRing F :=
  Ideal.Quotient.mk _ (pderiv i F)

abbrev Slice (F : Bin K) (i : Fin 2) := Localization.Away (derivative F i)

def basic (F : Bin K) (i : Fin 2) : SpecOf (Slice F i) ⟶ SpecOf (CoordinateRing F) :=
  Copies.projection (CoordinateRing F) (Slice F i)

instance basic_open (F : Bin K) (i : Fin 2) : IsOpenImmersion (basic F i) := by
  unfold basic Copies.projection Slice
  infer_instance

theorem basic_range (F : Bin K) (i : Fin 2) :
    (basic F i).opensRange = PrimeSpectrum.basicOpen (derivative F i) :=
  Scheme.Hom.opensRange_localizationAway (R:=CommRingCat.of (CoordinateRing F)) _

end
end EPI.Incidence.Coble.JacobianOpen
