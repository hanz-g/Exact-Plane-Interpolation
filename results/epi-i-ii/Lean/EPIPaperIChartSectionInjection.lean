import EPIPaperISymbolReadingLinear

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

variable {C : FlagAtlas.{u,v,w} K} {L : C.Total q}

namespace FlagAtlas.Total.Pullback
variable (P : L.Pullback x y (tau K))

theorem linearRead_inj (hq : 0 < q) (H : P.scalars) (hx : fibre K x ≠ 0)
    (j : P.detects) :
    ∃ i, Function.Injective (P.linearRead (D:=D) (b:=b) (w:=w) (p:=p) (a:=a) (c:=c) hq H i) := by
  obtain ⟨i,reg,inj⟩ := j
  refine ⟨i,(injective_iff_map_eq_zero _).mpr ?_⟩
  intro u e
  obtain ⟨F,_,h,l⟩ := symbol_witness u
  have hf := allowed_le _ _ _ _ _ _ _ _ h
  change P.atChart hq i u = 0 at e
  rw [P.chart_readback hq i hf l,(L.X i).read_zero] at e
  apply Subtype.ext
  rw [← l]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (P.detect_at (parameter K) hx hq i reg inj hf e)

def projection (i : C.chart) (m : ℕ) : C.Family m →ₗ[K] (Fin (m+1) → C.A i) where
  toFun v j := (L.X i).red (P.d i) * v i j
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' _ _ := by ext; simp

theorem values (hq : 0 < q) (H : P.scalars) (sites : P.marked D b)
    (fits : L.fits P.y p a c w) (i : C.chart) (u : symbols D b x y q p a c w) :
    P.linearRead hq H i u ∈ (C.space (w/q)).map (P.projection i _) := by
  obtain ⟨F,tr,h,l⟩ := symbol_witness u
  obtain ⟨f,d⟩ := P.covered sites _ F tr
  refine ⟨_,P.lift_symbol hq h d fits,?_⟩
  change _ = P.atChart hq i u
  have hf := allowed_le _ _ _ _ _ _ _ _ h
  rw [P.chart_readback hq i hf l]
  funext j
  exact (WeightChart.read_mul hq (P.pushes i hf)
    (allowed_le _ _ _ _ _ _ _ _ (P.allowed_on_charts hq h d i))
    (weight_of_power _ _ (d i)) j).symm

theorem symbol_size (hq : 0 < q) (H : P.scalars) (hx : fibre K x ≠ 0)
    (j : P.detects) (sites : P.marked D b) (fits : L.fits P.y p a c w)
    [FiniteDimensional K (C.space (w/q))] :
    finrank K (symbols D b x y q p a c w) ≤ finrank K (C.space (w/q)) := by
  obtain ⟨i,e⟩ := P.linearRead_inj (D:=D) (b:=b) (w:=w) (p:=p) (a:=a) (c:=c) hq H hx j
  let f := (P.linearRead hq H i).codRestrict _ (P.values hq H sites fits i)
  have inj : Function.Injective f := fun _ _ k => e (congrArg Subtype.val k)
  exact (LinearMap.finrank_le_finrank_of_injective inj).trans (Submodule.finrank_map_le _ _)

end FlagAtlas.Total.Pullback

end
end EPI.Incidence.Coble.TwoWeights
