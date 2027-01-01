import EPIPaperISymbolAtChart

namespace EPI.Incidence.Coble.TwoWeights
open EPIPaperI.ActualInitialWeightIdeals
noncomputable section
set_option autoImplicit false
universe u v w

namespace WeightChart
variable {S : Type u} [CommRing S] (X : WeightChart S) {w q : ℕ}

theorem read_add (hq : 0 < q) {f g : X.total}
    (h : f ∈ initialWeightIdeal X.x X.t q w) (k : g ∈ initialWeightIdeal X.x X.t q w) :
    X.read hq (Ideal.add_mem _ h k) = X.read hq h + X.read hq k := by
  have z : classOf (Ideal.add_mem _ h k) = classOf h + classOf k :=
    Subtype.ext rfl
  funext j
  simp only [read,z,Function.comp_apply,map_add,Pi.add_apply]
end WeightChart

open EPI.Incidence.Coble.Normal FastCurve PowerSeries Module
variable {K : Type u} [Field K]
open Marked hiding X
open BiranII EPIOneMarkedRees EPI.PolynomialJet EPIShared.ActualAtSitesMatrix
open Image Bridge Smoothing Seam MarkedSlice IntegralSpecialization
variable {D : Div} {v : Ten → K × K} {b : Ten → PowerSeries K × PowerSeries K}
variable {x y g : coeffRing K} {q p a c w : ℕ}
variable {f s r : R K}

variable {C : FlagAtlas.{u,v,w} K} {L : C.Total q}

namespace FlagAtlas.Total.Pullback
variable (P : L.Pullback x y (tau K))

def linearRead (hq : 0 < q) (H : P.scalars) (i : C.chart) :
    symbols D b x y q p a c w →ₗ[K] (Fin (w/q+1) → C.A i) where
  toFun := P.atChart hq i
  map_add' u v := by
    obtain ⟨f,_,h,r⟩ := symbol_witness u
    obtain ⟨g,_,k,s⟩ := symbol_witness v
    have e : symbolMap x q w (f+g) = (u+v).val := by rw [map_add,r,s];rfl
    have m := allowed_le _ _ _ _ _ _ _ _ h
    have n := allowed_le _ _ _ _ _ _ _ _ k
    rw [P.chart_readback hq i (Ideal.add_mem _ m n) e,
        P.chart_readback hq i m r,P.chart_readback hq i n s]
    have g' := (L.X i).read_add hq (P.pushes i m) (P.pushes i n)
    refine Eq.trans ?_ g'
    funext j
    have e' := WeightChart.read_mul hq (P.pushes i (Ideal.add_mem _ m n))
      (Ideal.add_mem _ (P.pushes i m) (P.pushes i n)) (d:=1)
      (by rw [map_add,one_mul,sub_self];exact Ideal.zero_mem _) j
    rwa [map_one,one_mul] at e'
  map_smul' d u := by
    obtain ⟨f,_,h,r⟩ := symbol_witness u
    have m := allowed_le _ _ _ _ _ _ _ _ h
    let k : coeffRing K := MvPolynomial.C (PowerSeries.C d)
    have e : symbolMap x q w (k*f) = (d • u).val := by
      have t : d • f = k*f := by
        rw [Algebra.smul_def,MvPolynomial.algebraMap_apply, PowerSeries.algebraMap_apply]
        rfl
      rw [← t]
      rw [map_smul,r];rfl
    rw [P.chart_readback hq i (Ideal.mul_mem_left _ k m) e,P.chart_readback hq i m r]
    funext j
    have r' := WeightChart.read_mul hq (P.pushes i (Ideal.mul_mem_left _ k m))
      (P.pushes i m) (d:=P.φ i k) (by rw [map_mul,sub_self];exact Ideal.zero_mem _) j
    rw [show (L.X i).red (P.φ i k) = _ from H i d] at r'
    exact r'.trans (Algebra.smul_def d _).symm

end FlagAtlas.Total.Pullback

end
end EPI.Incidence.Coble.TwoWeights
