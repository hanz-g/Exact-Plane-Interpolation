import EPI.ChartExtension
import BiranIIActualReesProjection
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.AlgebraicGeometry.IdealSheaf.Module

/-! Actual global sections of an ideal extended to the Rees scheme.
In particular the coefficient arrow is the restriction along the
original structural morphism to Spec A. -/
namespace EPI.ChartExtension
open BiranII AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
variable {A : Type u} [CommRing A] (I J : Ideal A)

abbrev blowup := Proj (ReesG I)

def coefficient : A →+* Γ(blowup I, ⊤) :=
  algebraMap A (reesProjGamma I)

def weighted : (blowup I).IdealSheafData := schemeExtendedIdeal (coefficient I) J

theorem global_test (s : Γ(blowup I, ⊤)) :
    s ∈ (weighted I J).sections ⊤ ↔
      ∀ t : actualReesIndex I, actualReesProjRead I t s ∈
        J.map (algebraMap A (actualReesChart I t)) := by
  let r (t : actualReesIndex I) :
      Γ(blowup I, ⊤) →+* actualReesChart I t := (actualReesProjRead I t).toRingHom
  have read (t : actualReesIndex I) :
      r t = (reesAffineCoord I t).toRingHom.comp (affineChartRestrict (reesPrincipalAffineOpens I) t) :=
    projChartStructureRead_eq_restriction (ReesG I) (actualReesMonomial I t)
      (reesAlgebra.monomialDegreeOne_mem_grade t.property.1) (by decide : 0 < 1)
  have e (t : actualReesIndex I) : (r t).comp (coefficient I) =
      algebraMap A (actualReesChart I t) := RingHom.ext ((actualReesProjRead I t).commutes)
  refine (mem_closedExtendedIdealGamma_iff (coefficient I) J (reesPrincipalAffineOpens I)
    (nonzero_rees_charts_cover I) (reesAffineCoord I) r read s).trans ?_
  exact forall_congr' fun t => by rw [e];rfl

theorem coefficient_test (a : A) :
    coefficient I a ∈ (weighted I J).sections ⊤ ↔
      ∀ t : actualReesIndex I, algebraMap A (actualReesChart I t) a ∈
        J.map (algebraMap A (actualReesChart I t)) := by
  rw [global_test]
  apply forall_congr'
  intro t
  have e : actualReesProjRead I t (coefficient I a) = algebraMap A (actualReesChart I t) a :=
    actualRees_read_coeff I t a
  rw [e]

theorem coefficient_mem (a : A) (h : a ∈ J) :
    coefficient I a ∈ (weighted I J).sections ⊤ :=
  (coefficient_test I J a).mpr fun _ => Ideal.mem_map_of_mem _ h

end
end EPI.ChartExtension
