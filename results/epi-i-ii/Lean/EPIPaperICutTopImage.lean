import EPIPaperICutDimension
import EPIPaperIChartTopRestriction

/-! The visible top term on the actual curve, with the common
crossing factor removed. The opposite equation only needs to be
regular modulo the central equation. -/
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

namespace MarkedCharts
variable (M : MarkedCharts v b A x q) (l : Ten) (i : Fin 2)

def tailMap (f : R K) (m : ℕ) : (Fin (m+1) → Coord f) →ₗ[K] Coord f :=
  LinearMap.proj (Fin.last m)

def multiplier (f s : R K) (c : ℕ) :=
  LinearMap.mulLeft K (res f s ^ c)

theorem multiplier_injective (cop : IsRelPrime f s) (c : ℕ) :
    Function.Injective (multiplier f s c) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u h
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective u
  change res f s ^ c * res f r = 0 at h
  rw [← map_pow,← map_mul,res_zero] at h
  exact res_zero.mpr (cop.pow_right.dvd_of_dvd_mul_left h)

def image (M : MarkedCharts v b A x q) (D : Div) (y : coeffRing K) (p a c : ℕ) :
    Submodule K (Coord (fibre K x)) :=
  ((M.cut D y p a c a).map (tailMap (fibre K x) a)).comap (multiplier (fibre K x) (fibre K y) c)

theorem image_dimension (M : MarkedCharts v b A x q) (D : Div) (p a c : ℕ)
    (cop : IsRelPrime (fibre K x) (fibre K y)) :
    FiniteDimensional K (M.image D y p a c) ∧
      finrank K (M.image D y p a c) ≤ finrank K (M.cut D y p a c a) := by
  let L : M.image D y p a c →ₗ[K] (M.cut D y p a c a).map (tailMap _ a) :=
    ((multiplier (fibre K x) (fibre K y) c).comp (M.image D y p a c).subtype).codRestrict _
      fun u => u.property
  have i : Function.Injective L :=
    fun _ _ e => Subtype.ext (multiplier_injective cop c (congrArg Subtype.val e))
  exact ⟨FiniteDimensional.of_injective L i,
    (LinearMap.finrank_le_finrank_of_injective i).trans (Submodule.finrank_map_le _ _)⟩

theorem include_trace [Infinite K] (M : MarkedCharts v b A x q) (hq : 0 < q)
    (tr : truncated D b (q*a) g) (h : g ∈ allowed x y (tau K) q p a c (q*a))
    (eq : res (fibre K x ^ (a+1)) (fibre K g) = embedTrace (fibre K x) (fibre K y) a c
      (res (fibre K x) r)) : res (fibre K x) r ∈ M.image D y p a c := by
  rw [embed_res,← sub_eq_zero,← map_sub,res_zero,mul_assoc] at eq
  obtain ⟨G,hG⟩ := (parameter K).onto (fibre K y ^ c * r)
  rw [← hG] at eq
  have t := allowed_le _ _ _ _ _ _ _ _ h
  have l := WeightChart.read_last (X := planeChart M.curve.nz) hq (r:=G) t eq
  have e := M.read_mem hq tr h
  have z : (∃ u ∈ M.cut D y p a c (q*a/q), tailMap (fibre K x) (q*a/q) u =
      multiplier (fibre K x) (fibre K y) c (res (fibre K x) r)) := by
    refine ⟨_,e,l.trans ?_⟩
    rw [red_plane,hG,map_mul,map_pow]
    rfl
  rw [Nat.mul_div_cancel_left _ hq] at z
  exact z

theorem top_inclusion [Infinite K] (M : MarkedCharts v b A x q) (hq : 0 < q) :
    topImages D b x y p a c hq ≤ M.image D y p a c := by
  intro z m
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨u,hu,e⟩ := m
  obtain ⟨g,t,h,l⟩ := symbol_witness (⟨u,hu⟩ : symbols D b x y q p a c (q*a))
  exact M.include_trace hq t h ((congrArg (topProjection x a hq) l).trans e)

end MarkedCharts

end
end EPI.Incidence.Coble.TwoWeights
