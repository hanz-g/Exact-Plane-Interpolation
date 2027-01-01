import EPIPaperIFilteredTopBound
import EPIPaperITopTrace

/-! Every element of the plane top image is a genuine chart image.
The plane representative need only agree with the specified lift
modulo x^(a+1). -/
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

theorem lift_trace (hq : 0 < q) (H : P.scalars) (sites : P.marked D b)
    (fits : L.fits P.y p a c (q*a)) (tr : truncated D b (q*a) g)
    (h : g ∈ allowed x y (tau K) q p a c (q*a))
    (eq : res (fibre K x ^ (a+1)) (fibre K g) = embedTrace (fibre K x) (fibre K y) a c
      (res (fibre K x) r)) :
    res (fibre K x) r ∈ P.top hq H a c := by
  rw [embed_res,← sub_eq_zero,← map_sub,res_zero] at eq
  obtain ⟨s,hs⟩ := eq
  let u := fibre K y ^ c * r + fibre K x * s
  obtain ⟨G,hG⟩ := (parameter K).onto u
  have e : fibre K g = fibre K x ^ a * fibre K G := by
    rw [hG,← sub_add_cancel (fibre K g)
      (fibre K x ^ a * fibre K y ^ c * r),hs]
    unfold u
    ring
  obtain ⟨f,d⟩ := P.covered sites _ g tr
  refine (P.top_iff hq H _).mpr ⟨_,P.lift_symbol hq h d fits,fun i => ?_⟩
  rw [P.top_value hq h d e,← P.curve_read hq H i G,hG]
  have z : res (fibre K x) (fibre K x) = 0 := res_zero.mpr (dvd_refl _)
  simp only [u,map_add,map_mul,map_pow,z,zero_mul,add_zero,P.curve_read,residual,
    LinearMap.coe_mk,AddHom.coe_mk]

theorem top_le (hq : 0 < q) (H : P.scalars) (sites : P.marked D b)
    (fits : L.fits P.y p a c (q*a)) : topImages D b x y p a c hq ≤ P.top hq H a c := by
  intro z m
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [topImages,Submodule.mem_comap,symbols_eq_map] at m
  obtain ⟨u,⟨n,⟨⟨s,l,rfl⟩,hm⟩,rfl⟩,e⟩ := m
  refine P.lift_trace hq H sites fits (g:=planeColumn K D s)
    ⟨s,rfl,l⟩ ((restored_mem_iff s).mp hm) ?_
  rw [LinearMap.comp_apply,symbol_read,top_projection] at e
  exact e

end FlagAtlas.Total.Pullback

end
end EPI.Incidence.Coble.TwoWeights
