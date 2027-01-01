import EPIPaperIMarkedSmoothFix

/-! The adapted coordinates independently prescribe the two normal directions and the common parameter in the fixed frame. -/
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

theorem free (h : Adapted v f p H k S) (x : Fin 10 → K) (y : Fin 1 → K) (z : K) :
    ∃ w : Motion K, sense h.left f w = x ∧ sense h.right p w = y ∧
    project (frame H.four) w = 0 ∧ w k.1 k.2 = z := by
  let A : Axes (D K) := ⟨eps ∘ x,eps ∘ y,eps z⟩
  have u : A.small (red K) := ⟨rfl,rfl,rfl⟩
  obtain ⟨b,r⟩ := (h.inverse (dual_thick K) u).exists
  obtain ⟨q,t,e⟩ := r.speeds h
  have a := (r.info h (dual_thick K)).1.2
  refine ⟨velocity b,h.left.basis.1 ((sense_eq h.left f _).trans q),
    h.right.basis.1 ((sense_eq h.right p _).trans t),?_,e⟩
  funext j
  change (markCoordinate (b (H.four j.1)) j.2).snd = 0
  rw [a]
  rcases j with ⟨i,m⟩
  fin_cases m <;> rfl

theorem full (h : Adapted v f p H k S) (x : Fin 10 → K) (y : Fin 1 → K)
    (r : Fin 4 × Fin 2 → K) (z : K) :
    ∃ w : Motion K, sense h.left f w = x ∧ sense h.right p w = y ∧
      project (frame H.four) w = r ∧ w k.1 k.2 = z := by
  obtain ⟨t,rfl⟩ := any_frame H.four r
  obtain ⟨w,u,l,m,n⟩ := free h (x - sense h.left f t) (y - sense h.right p t) (z - t k.1 k.2)
  refine ⟨w+t,by rw [map_add,u,sub_add_cancel],by rw [map_add,l,sub_add_cancel],?_,?_⟩
  · change project _ w + project _ t = _
    rw [m,zero_add]
  change w k.1 k.2 + t k.1 k.2 = _
  rw [n,sub_add_cancel]

end
end EPI.Incidence.Coble.MarkedSmooth
