import EPI.SeamLineSchemeTest

/-! The geometric map from a strict-transform surface piece to an affine parameter chart is open. -/
namespace EPI.Incidence.Coble.LineScheme
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open scoped AlgebraicGeometry
universe u
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Image EPI.Incidence.Coble.ParameterOpen
variable {e : FieldOfDefinition →+* K} {F : H 3 K} {i k : Fin 2}
variable {U W : ParameterOpen.Window e F} {Q Q' : NormalBase.Quartics (point e)}
variable (G : Piece K)

theorem algebra_map : pull (ParameterOpen.line G) =
    Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) (Param G))) := by
  unfold pull
  rw [show (ParameterOpen.line G).toRingHom = algebraMap (Polynomial K) (Param G) from
    RingHom.ext (line_map G)]

instance open_param : IsOpenImmersion (pull (ParameterOpen.line G)) := by
  rw [algebra_map]
  let := principal_local G
  exact IsOpenImmersion.of_isLocalization (principal G)

theorem reaches_prime (x : PrimeSpectrum (Polynomial K)) (h : principal G ∉ x.asIdeal) :
    ∃ y : affine (Param G), pull (ParameterOpen.line G) y = x := by
  rw [algebra_map]
  let := principal_local G
  exact (Set.ext_iff.mp (PrimeSpectrum.localization_away_comap_range (Param G) (principal G)) x).mpr h

def fromSurface (d : Identification G) : Polynomial K →ₐ[K] Surface G :=
  d.iso.symm.toAlgHom.comp (ParameterOpen.line G)

theorem reads (d : Identification G) : fromSurface G d X = coordinate G := d.readback.1

theorem independent (d b : Identification G) : fromSurface G d = fromSurface G b :=
  Polynomial.algHom_ext ((reads G d).trans (reads G b).symm)

instance open_fromSurface (d : Identification G) : IsOpenImmersion (pull (fromSurface G d)) := by
  rw [fromSurface,pull_comp]
  infer_instance

end
end EPI.Incidence.Coble.LineScheme
