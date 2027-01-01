import EPIPaperIMarkedSmoothTransverse

/-! Additional marked conditions are genuine coordinate hyperplanes in affine twenty-space. -/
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

def pin (v : Ten → K × K) (j : Ten × Fin 2) : Ambient K :=
  MvPolynomial.X j - MvPolynomial.C (position v j)

def fixed (v : Ten → K × K) (e : ι → Ten × Fin 2) :=
  Ideal.span (Set.range (pin v ∘ e))

def project (e : ι → Ten × Fin 2) (w : Motion K) : ι → K :=
  fun i => w (e i).1 (e i).2

theorem pins (v : Ten → K × K) (e : ι → Ten × Fin 2) :
    Rows v (fixed v e) (project e) := by
  refine ⟨enter v ∘ pin v ∘ e,?_,fun w i => ?_⟩
  · rw [extend,fixed,Ideal.map_span,← Set.range_comp]
  rw [Function.comp_apply,Function.comp_apply,pin,map_sub,map_sub,move_x,
    move_in,varied,MvPolynomial.eval₂Hom_C]
  apply TrivSqZeroExt.ext
  · exact sub_self _
  exact sub_zero _

abbrev frame (τ : Fin 4 ↪ Ten) := fun i : Fin 4 × Fin 2 => (τ i.1,i.2)
abbrev frames (v : Ten → K × K) (τ : Fin 4 ↪ Ten) := fixed v (frame τ)
abbrev axis (k : Ten × Fin 2) := fun _ : Unit => k
abbrev mark (v : Ten → K × K) (k : Ten × Fin 2) := fixed v (axis k)

theorem any_frame (τ : Fin 4 ↪ Ten) : Function.Surjective (project (K:=K) (frame τ)) := by
  intro z
  let t : Four K := Function.curry z
  exact ⟨Function.extend τ t 0,funext fun i =>
    congrFun (τ.injective.extend_apply t 0 i.1) i.2⟩

end
end EPI.Incidence.Coble.MarkedSmooth
