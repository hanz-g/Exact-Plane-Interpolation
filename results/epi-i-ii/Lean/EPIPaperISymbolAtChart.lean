import EPIPaperIDivisorAtlas

/-! One can choose an actual marked polynomial for every element of
the symbol space. Its value in a chart is independent of that choice. -/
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


theorem symbol_witness (u : symbols D b x y q p a c w) :
    ∃ F, truncated D b w F ∧ F ∈ allowed x y (tau K) q p a c w ∧
      symbolMap x q w F = u.val := by
  obtain ⟨u,h⟩ := u
  rw [symbols_eq_map] at h
  obtain ⟨m,⟨⟨z,l,rfl⟩,n⟩,e⟩ := h
  rw [LinearMap.comp_apply,symbol_read] at e
  exact ⟨planeColumn K D z,⟨z,rfl,l⟩,(restored_mem_iff z).mp n,e⟩

variable {C : FlagAtlas.{u,v,w} K} {L : C.Total q}

namespace FlagAtlas.Total.Pullback
variable (P : L.Pullback x y (tau K))

theorem pushes (i : C.chart) {F : coeffRing K}
    (h : F ∈ initialWeightIdeal x (tau K) q w) :
    P.φ i F ∈ initialWeightIdeal (L.X i).x (L.X i).t q w :=
  initialWeightIdeal_le_of_coordinate_change q w (P.eq i) (map_weight _ (P.base i) h)

def atChart (hq : 0 < q) (i : C.chart) (u : symbols D b x y q p a c w) :=
  (L.X i).read hq (P.pushes i (allowed_le _ _ _ _ _ _ _ _
    (symbol_witness u).choose_spec.2.1))

theorem chart_readback (hq : 0 < q) (i : C.chart)
    {F : coeffRing K} (h : F ∈ initialWeightIdeal x (tau K) q w)
    {u : symbols D b x y q p a c w} (l : symbolMap x q w F = u.val) :
    P.atChart hq i u = (L.X i).read hq (P.pushes i h) := by
  have k := (symbol_witness u).choose_spec.2
  have ht : symbolMap x q w ((symbol_witness u).choose - F) = 0 := by
    rw [map_sub,k.2,l,sub_self]
  have t : (symbol_witness u).choose - F ∈ initialWeightIdeal x (tau K) q (w+1) :=
    (Submodule.Quotient.mk_eq_zero _).mp ht
  have v := P.pushes i (w:=w+1) (F:=(symbol_witness u).choose-F) t
  rw [map_sub] at v
  funext j
  have e := WeightChart.read_mul hq (P.pushes i (allowed_le _ _ _ _ _ _ _ _ k.1))
    (P.pushes i h) (d:=1) (by rwa [one_mul]) j
  rw [map_one,one_mul] at e
  exact e

end FlagAtlas.Total.Pullback

end
end EPI.Incidence.Coble.TwoWeights
