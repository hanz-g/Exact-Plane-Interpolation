import EPIPaperIMarkedSmoothCoframe

/-! The kernel description refers to dual points of the very tenfold cut by the slow minors and the fixed marks. -/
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

abbrev space (h : Adapted v f p H k S) := LinearMap.ker (cutRows h)

theorem tangent_ten (h : Adapted v f p H k S) (w : Motion K) :
    Tangent v (sectionTen v H.four k) w ↔ w ∈ space h := by
  have q := (((equations h).2.stack (pins v (frame H.four))).stack
    (pins v (axis k))).tangent w
  rw [q,space,LinearMap.mem_ker]
  constructor
  · intro e
    exact Prod.ext (Prod.ext
      (funext fun i => congrFun e (.inl (.inl i)))
      (funext fun i => congrFun e (.inl (.inr i)))) (congrFun e (.inr ()))
  intro e
  have a : sense h.right p w = 0 := congrArg (fun u => u.1.1) e
  have b : project (frame H.four) w = 0 := congrArg (fun u => u.1.2) e
  have c : w k.1 k.2 = 0 := congrArg Prod.snd e
  funext i
  rcases i with (i|i)|⟨⟩
  · exact congrFun a i
  · exact congrFun b i
  exact c

end
end EPI.Incidence.Coble.MarkedSmooth
