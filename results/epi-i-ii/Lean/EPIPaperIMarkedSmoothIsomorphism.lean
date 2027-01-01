import EPIPaperIMarkedSmoothTangentTen

/-! The differential of the fast condition on the tangent space of the slow tenfold is an isomorphism. -/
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

theorem fast_isomorphism (h : Adapted v f p H k S) :
    Function.Bijective ((Transverse.differential v fast f).domRestrict (space h)) := by
  constructor
  · intro a b e
    have u : sense h.left f a.val = sense h.left f b.val := by
      apply h.left.basis.1
      exact (sense_eq h.left f a.val).trans (e.trans (sense_eq h.left f b.val).symm)
    exact Subtype.ext ((bijective h).1
      (Prod.ext u ((LinearMap.mem_ker.mp a.property).trans (LinearMap.mem_ker.mp b.property).symm)))
  intro y
  obtain ⟨x,rfl⟩ := h.left.basis.2 y
  obtain ⟨w,r⟩ := (bijective h).2 (x,0)
  have a : sense h.left f w = x := congrArg Prod.fst r
  exact ⟨⟨w,LinearMap.mem_ker.mpr (congrArg Prod.snd r)⟩,
    (sense_eq h.left f w).symm.trans (congrArg (classes v S.left) a)⟩

def fastIso (h : Adapted v f p H k S) : space h ≃ₗ[K] Coker v fast :=
  LinearEquiv.ofBijective _ (fast_isomorphism h)

theorem fastIso_apply (h : Adapted v f p H k S) (w : space h) :
    fastIso h w = Transverse.differential v fast f w.val := rfl

theorem slow_zero (h : Adapted v f p H k S) (w : space h) :
    Transverse.differential v slow p w.val = 0 := by
  have x : sense h.right p w.val = 0 := congrArg (fun v => v.1.1)
    (LinearMap.mem_ker.mp w.property)
  rw [← sense_eq h.right,x,map_zero]

end
end EPI.Incidence.Coble.MarkedSmooth
