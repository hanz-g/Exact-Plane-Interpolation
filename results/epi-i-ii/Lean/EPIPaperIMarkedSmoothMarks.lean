import EPIPaperIMarkedSmoothPolynomial

/-! Ambient coordinates of ordered affine marks and the scheme cut out by maximal jet minors. -/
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

abbrev Ambient (K : Type*) [Field K] := MvPolynomial (Ten × Fin 2) K

def sites (K : Type*) [Field K] (i : Ten) : Ambient K × Ambient K :=
  (MvPolynomial.X (i,0),MvPolynomial.X (i,1))

def atMarks (v : Ten → K × K) : Ambient K →+* K :=
  MvPolynomial.eval (position v)

theorem atMarks_surj (v : Ten → K × K) : Function.Surjective (atMarks v) :=
  fun x => ⟨MvPolynomial.C x,MvPolynomial.eval_C _⟩

theorem ambient_count : Fintype.card (Ten × Fin 2) = 20 := by decide

abbrev Base (v : Ten → K × K) := Local (atMarks v)
abbrev enter (v : Ten → K × K) := algebraMap (Ambient K) (Base v)
abbrev origin (v : Ten → K × K) := value (atMarks v)
abbrev family (v : Ten → K × K) := reduceMarks (enter v) (sites K)

theorem base_point (v : Ten → K × K) : reduceMarks (origin v) (family v) = v := by
  funext i
  have u (j : Ten × Fin 2) :
      origin v (enter v (MvPolynomial.X j)) = position v j :=
    (value_map (atMarks v) _).trans (MvPolynomial.eval_X _)
  exact Prod.ext (u (i,0)) (u (i,1))

abbrev locus (K : Type*) [Field K] (a : Div) : Ideal (Ambient K) := jump a (sites K)

theorem original (K : Type*) [Field K] (a : Div) :
    (universalJump a).map (evaluateFamily (sites K)) = locus K a := jump_eq _ _

theorem local_locus (v : Ten → K × K) (a : Div) :
    extend (atMarks v) (locus K a) = jump a (family v) := by
  rw [extend,locus,jump,maximal_map,jet_map]
  rfl

end
end EPI.Incidence.Coble.MarkedSmooth
