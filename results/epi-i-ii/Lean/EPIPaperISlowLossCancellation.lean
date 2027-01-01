import EPIPaperIIncidenceOnSmoothing

/-! The slow predecessor term is already counted by the dimension
of the full slow space in the rank branch. It can be removed there
without assuming any predecessor vanishes. -/
namespace EPI.Incidence.Coble.TwoWeights
open EPI.Incidence.Coble.Normal FastCurve PowerSeries Module
noncomputable section
set_option autoImplicit false
universe u v w
variable {K : Type u} [Field K]
open Marked hiding X
open BiranII EPIOneMarkedRees EPI.PolynomialJet EPIShared.ActualAtSitesMatrix
open Image Bridge Smoothing Seam MarkedSlice IntegralSpecialization
variable {D : Div} {v : Ten → K × K} {b : Ten → PowerSeries K × PowerSeries K}
variable {x y g : coeffRing K} {q p a c w : ℕ}
variable {f s r : R K}
open EPIPaperI.ActualInitialWeightIdeals


attribute [local instance 2100] Field.toCommRing
open MvPolynomial hiding X C constantCoeff
variable {d n j m : ℕ}

open PlaneBlowup
variable {A : Div}

open EPI.Incidence.Coble.Germ EPI.Incidence.Coble.Cusp
variable {T B : Div} {j : ℤ}
variable (U : MarkedCharts v b A x q) (V : MarkedCharts v b B y p)

open LinearMap
namespace MarkedCharts

theorem project_range (U : MarkedCharts v b A x q)
    (D : Div) (y : coeffRing K) (p a c : ℕ) :
    range (U.project D y p a c a) =
      (U.image D y p a c).map (multiplier (fibre K x) (fibre K y) c) := by
  rw [project,range_domRestrict,image]
  refine le_antisymm ?_ (Submodule.map_comap_le _ _)
  rintro _ ⟨u,h,rfl⟩
  have e := (U.mem_cut.mp h).1.2 (Fin.last a)
  rw [profileIdeals,Ideal.mem_span_singleton,Fin.val_last,order,
    Nat.sub_self,Nat.mul_zero,Nat.zero_div,Nat.sub_zero] at e
  obtain ⟨r,hr⟩ := e
  have t : multiplier (fibre K x) (fibre K y) c r = tailMap _ a u := hr.symm
  exact ⟨r,⟨u,h,t.symm⟩,t⟩

theorem split_dimension (U : MarkedCharts v b A x q) (D : Div) (p c : ℕ)
    (cop : IsRelPrime (fibre K x) (fibre K y)) (ha : 0 < a) :
    finrank K (U.image D y p a c) + finrank K (U.cut D y p a c (a-1)) =
      finrank K (U.cut D y p a c a) := by
  have e := (U.project D y p a c a).finrank_range_add_finrank_ker
  rwa [project_range,← (Submodule.equivMapOfInjective _ (multiplier_injective cop c)
    (U.image D y p a c)).finrank_eq,U.ker_dimension _ _ _ _ ha] at e

end MarkedCharts

theorem slow_cancellation (cop : IsRelPrime (fibre K x) (fibre K y))
    (ha : 0 < a) (hc : 0 < c) (ta : A.1 ≤ T.1) (tb : B.1 ≤ T.1)
    (r : FastRank v T (fibre K x) (fibre K y) (U.image D y p a c) (V.image D x q c a) j) :
    (finrank K (ker (system U V D T a c)) : ℤ) ≤
      finrank K (U.cut D y p a c (a-1)) +
        max ((finrank K (sections v (T-A)) : ℤ) + finrank K (V.cut D x q c a (c-1)))
          ((finrank K (sections v (T-B)) : ℤ) + finrank K (V.cut D x q c a c) - j) := by
  obtain ⟨fd,_⟩ := V.image_dimension D q c a cop.symm
  have u := residual_rank U.curve V.curve ta tb (U.image D y p a c) (V.image D x q c a)
    (ts := finrank K (V.image D x q c a)) (es:=0) (le_of_eq (sub_zero _).symm) r
  have e := V.split_dimension D q a cop.symm hc
  rw [system_dimension U V D T ha hc]
  omega

end
end EPI.Incidence.Coble.TwoWeights
