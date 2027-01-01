import EPIPaperIArcSymbolWindows

/-! A restricted top coefficient in I, Lemma 3.1. Multiplication by
f^a s^c sends the class modulo f to the ring modulo f^(a+1).
It is injective even at the crossing. The top projection of an allowed
symbol is taken through this map. -/
namespace EPI.Incidence.Coble.TwoWeights
open EPI.Incidence.Coble.Normal FastCurve PowerSeries Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K]
open Marked hiding X
open BiranII EPIOneMarkedRees EPI.PolynomialJet EPIShared.ActualAtSitesMatrix
open Image Bridge Smoothing Seam MarkedSlice IntegralSpecialization
variable {D : Div} {v : Ten → K × K} {b : Ten → PowerSeries K × PowerSeries K}
variable {x y g : coeffRing K} {q p a c w : ℕ}
variable {f s r : R K}
open EPIPaperI.ActualInitialWeightIdeals

def centralAlg (K : Type*) [Field K] : coeffRing K →ₐ[K] R K :=
  MvPolynomial.mapAlgHom
    (show PowerSeries K →ₐ[K] K from
      { __ := (constantCoeff : PowerSeries K →+* K)
        commutes' := fun t => constantCoeff_C t })

def embedTrace (f s : R K) (a c : ℕ) : Coord f →ₗ[K] Coord (f^(a+1)) :=
  ((ideal f).restrictScalars K).liftQ
    ((res (f^(a+1))).toLinearMap.comp (LinearMap.mulLeft K (f^a*s^c))) (by
      intro r m
      rw [LinearMap.mem_ker]
      change res (f^(a+1)) (f^a*s^c*r) = 0
      rw [res_zero]
      obtain ⟨u,e⟩ := Ideal.mem_span_singleton.mp (show r ∈ ideal f from m)
      exact ⟨s^c*u,by rw [e,pow_succ];ring⟩)

theorem embed_res (f s r : R K) (a c : ℕ) :
    embedTrace f s a c (res f r) = res (f^(a+1)) (f^a*s^c*r) := rfl

theorem embed_injective (hf : f ≠ 0) (cop : IsRelPrime f s) (a c : ℕ) :
    Function.Injective (embedTrace f s a c) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u h
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective u
  change embedTrace f s a c (res f r) = 0 at h
  rw [embed_res,res_zero,pow_succ,mul_assoc,mul_dvd_mul_iff_left (pow_ne_zero _ hf)] at h
  exact res_zero.mpr (cop.pow_right.dvd_of_dvd_mul_left h)

theorem special_higher (hq : 0 < q)
    (h : g ∈ initialWeightIdeal x (tau K) q (q*a+1)) :
    (fibre K x)^(a+1) ∣ fibre K g := by
  have k : a+1 ≤ ceil (q*a+1) q := by
    by_contra! t
    have := (ceil_le hq (q*a+1) a).mp (by omega)
    omega
  exact (pow_dvd_pow _ k).trans ((parameter K).special_dvd hq h)

def topProjection (x : coeffRing K) (a : ℕ) (hq : 0 < q) :
    (coeffRing K ⧸ (initialWeightIdeal x (tau K) q (q*a+1)).restrictScalars K)
      →ₗ[K] Coord ((fibre K x)^(a+1)) :=
  ((initialWeightIdeal x (tau K) q (q*a+1)).restrictScalars K).liftQ
    ((res _).toLinearMap.comp (centralAlg K).toLinearMap) (by
      intro g m
      rw [LinearMap.mem_ker]
      exact res_zero.mpr (special_higher hq m))

theorem top_projection (x g : coeffRing K) (a : ℕ) (hq : 0 < q) :
    topProjection x a hq (symbolMap x q (q*a) g) =
      res ((fibre K x)^(a+1)) (fibre K g) := rfl

def topImages (D : Div) (b : Ten → PowerSeries K × PowerSeries K)
    (x y : coeffRing K) (p a c : ℕ) (hq : 0 < q) : Submodule K (Coord (fibre K x)) :=
  ((symbols D b x y q p a c (q*a)).map (topProjection x a hq)).comap
    (embedTrace (fibre K x) (fibre K y) a c)

theorem top_mem (hq : 0 < q) (tr : truncated D b (q*a) g)
    (m : g ∈ allowed x y (tau K) q p a c (q*a))
    (e : fibre K g = fibre K x ^ a * fibre K y ^ c * r) :
    res (fibre K x) r ∈ topImages D b x y p a c hq := by
  refine ⟨symbolMap x q (q*a) g,Submodule.subset_span ⟨g,tr,m,rfl⟩,?_⟩
  rw [top_projection,e,embed_res]

end
end EPI.Incidence.Coble.TwoWeights
