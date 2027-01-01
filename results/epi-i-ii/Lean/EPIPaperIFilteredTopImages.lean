import EPIPaperICentralDivisorReadback

/-! Read the top image in the one plane coordinate ring used by the
residual rank test. Each chart records the exceptional and crossing
factors before cancellation. -/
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

def residual (hq : 0 < q) (H : P.scalars) (a c : ℕ) :
    Coord (fibre K x) →ₗ[K] (∀ i, C.A i) where
  toFun r i := (L.X i).red (P.u i) ^ a *
    ((L.X i).red (P.φ i y) ^ c * P.curve hq H i r)
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' _ _ := by ext; simp

def lastValue (m : ℕ) : C.Family m →ₗ[K] (∀ i, C.A i) where
  toFun v i := (L.X i).red (P.d i) * v i (Fin.last m)
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' _ _ := by ext; simp

def top (hq : 0 < q) (H : P.scalars) (a c : ℕ) : Submodule K (Coord (fibre K x)) :=
  ((C.space a).map (P.lastValue a)).comap (P.residual hq H a c)

theorem top_iff (hq : 0 < q) (H : P.scalars) (u : Coord (fibre K x)) :
    u ∈ P.top hq H a c ↔
      ∃ v ∈ C.space (q*a/q), ∀ i,
        (L.X i).red (P.d i) * v i (Fin.last _) = P.residual hq H a c u i := by
  rw [Nat.mul_div_cancel_left _ hq]
  change (∃ v ∈ C.space a, P.lastValue a v = _) ↔ _
  simp only [funext_iff]
  rfl

theorem top_mem_residual (hq : 0 < q) (H : P.scalars) (sites : P.marked D b)
    (fits : L.fits P.y p a c (q*a)) (tr : truncated D b (q*a) g)
    (h : g ∈ allowed x y (tau K) q p a c (q*a))
    (e : fibre K g = fibre K x ^ a * fibre K y ^ c * r) :
    res (fibre K x) r ∈ P.top hq H a c := by
  obtain ⟨f,d⟩ := P.covered sites _ g tr
  obtain ⟨u,rfl⟩ := (parameter K).onto r
  apply (P.top_iff hq H _).mpr
  refine ⟨_,P.lift_symbol hq h d fits,fun i => ?_⟩
  have eq : fibre K g = fibre K x ^ a * fibre K (y^c*u) := by
    rw [map_mul,map_pow,e,mul_assoc]
  rw [P.top_value hq h d eq]
  simp only [residual,LinearMap.coe_mk,AddHom.coe_mk,map_mul,map_pow,P.curve_read]

end FlagAtlas.Total.Pullback

end
end EPI.Incidence.Coble.TwoWeights
