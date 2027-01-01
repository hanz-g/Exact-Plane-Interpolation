import EPIPaperIMarkedSmoothFrame

/-! All twenty linearized equations in one coordinate isomorphism. -/
namespace EPI.Incidence.Coble.MarkedSmooth
noncomputable section
set_option autoImplicit false
open IsLocalRing MarkedSlice
open scoped KaehlerDifferential
variable {K P Q : Type*} [Field K] [CommRing P] [CommRing Q] {ι κ : Type*}

attribute [local instance] RingHom.ker_isPrime

open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Cusp EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.FastCurve EPI.Incidence.Coble.Germ
open EPIOneMarkedRees EPI.PolynomialJet
open Image Bridge EPIShared.ActualAtSitesMatrix
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {v : Ten → K × K} {f p : R K} {a : Div} {d : ℕ}

variable {H : Germ.Chart} {k : Ten × Fin 2} {S : Columns K}

def samples (K : Type*) [Field K] (e : ι → Ten × Fin 2) : Motion K →ₗ[K] (ι → K) where
  toFun := project e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def evaluateMotion (K : Type*) [Field K] (k : Ten × Fin 2) : Motion K →ₗ[K] K where
  toFun w := w k.1 k.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def cutRows (h : Adapted v f p H k S) :=
  ((sense h.right p).prod (samples K (frame H.four))).prod (evaluateMotion K k)

def allRows (h : Adapted v f p H k S) := (sense h.left f).prod (cutRows h)

theorem bijective (h : Adapted v f p H k S) : Function.Bijective (allRows h) := by
  have a : Function.Surjective (allRows h) := by
    rintro ⟨x,⟨y,r⟩,z⟩
    obtain ⟨w,u,t,q,d⟩ := full h x y r z
    exact ⟨w,Prod.ext u (Prod.ext (Prod.ext t q) d)⟩
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr a,a⟩
  simp [Motion,Vec,Ten,Module.finrank_prod,Module.finrank_pi_fintype]

end
end EPI.Incidence.Coble.MarkedSmooth
