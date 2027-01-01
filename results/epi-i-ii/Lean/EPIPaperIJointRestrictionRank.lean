import EPIPaperIResidualCriterion

/-! A single rank for two arbitrary trace spaces. The targets need
not be finite and no separate curve dimensions are required. -/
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


open Cusp LinearMap
variable {T : Div}

def tracePair (v : Ten → K × K) (T : Div) (f s : R K)
    (U : Submodule K (Coord f)) (V : Submodule K (Coord s)) :=
  (U.mkQ.comp (restrictTo v f T)).prod (V.mkQ.comp (restrictTo v s T))

theorem joint_ker (v : Ten → K × K) (T : Div) (f s : R K)
    (U : Submodule K (Coord f)) (V : Submodule K (Coord s)) :
    ker (tracePair v T f s U V) = both v T f s U V := by
  rw [tracePair,ker_prod,ker_comp,ker_comp,Submodule.ker_mkQ,Submodule.ker_mkQ]
  rfl

theorem joint_dimension (v : Ten → K × K) (T : Div) (f s : R K)
    (U : Submodule K (Coord f)) (V : Submodule K (Coord s)) :
    finrank K (range (tracePair v T f s U V)) + finrank K (both v T f s U V) =
      finrank K (sections v T) := by
  rw [← joint_ker]
  exact (tracePair v T f s U V).finrank_range_add_finrank_ker

theorem prod_rank {X A B : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    (f : X →ₗ[K] A) (g : X →ₗ[K] B) :
    finrank K (range (f.prod g)) = finrank K (range g) +
      finrank K (range (f.domRestrict (ker g))) := by
  have h : ker (f.domRestrict (ker g)) = (ker (f.prod g)).submoduleOf (ker g) := by
    ext r
    simp [Submodule.submoduleOf]
  have u := (f.domRestrict (ker g)).finrank_range_add_finrank_ker
  have z : ker (f.prod g) ≤ ker g := by rw [ker_prod]; exact inf_le_right
  rw [h,(Submodule.submoduleOfEquivOfLe z).finrank_eq] at u
  have k := g.finrank_range_add_finrank_ker
  have m := (f.prod g).finrank_range_add_finrank_ker
  omega

theorem rank_split (v : Ten → K × K) (T : Div) (f s : R K)
    (U : Submodule K (Coord f)) (V : Submodule K (Coord s)) :
    let Z := V.comap (restrictTo v s T)
    finrank K (range (tracePair v T f s U V)) =
      finrank K (range (V.mkQ.comp (restrictTo v s T))) +
      finrank K (range (U.mkQ.comp ((restrictTo v f T).domRestrict Z))) := by
  intro Z
  unfold tracePair
  rw [prod_rank,ker_comp,Submodule.ker_mkQ]
  rfl

end
end EPI.Incidence.Coble.TwoWeights
