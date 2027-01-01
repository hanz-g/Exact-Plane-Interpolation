import EPIPaperIMarkedSmoothFree

/-! The common locus after fixing the four marks is a smooth curve. A coordinate cuts the slow locus down to a smooth tenfold. -/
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

abbrev both (K : Type*) [Field K] := locus K fast ⊔ locus K slow

abbrev common (v : Ten → K × K) (τ : Fin 4 ↪ Ten) :=
  both K ⊔ frames v τ

abbrev sectionTen (v : Ten → K × K) (τ : Fin 4 ↪ Ten) (k : Ten × Fin 2) :=
  (locus K slow ⊔ frames v τ) ⊔ mark v k

theorem frame_curve [PerfectField K] (h : Adapted v f p H k S) :
    SmoothGerm (atMarks v) (common v H.four) 1 := by
  obtain ⟨a,b⟩ := equations h
  apply ((a.stack b).stack (pins v (frame H.four))).smooth _ (by simp)
  intro z
  obtain ⟨w,u,t,r,_⟩ := full h ((z ∘ Sum.inl) ∘ Sum.inl) ((z ∘ Sum.inl) ∘ Sum.inr)
    (z ∘ Sum.inr) 0
  refine ⟨w,?_⟩
  funext i
  rcases i with (i|i)|i
  · exact congrFun u i
  · exact congrFun t i
  exact congrFun r i

theorem ten [PerfectField K] (h : Adapted v f p H k S) :
    SmoothGerm (atMarks v) (sectionTen v H.four k) 10 := by
  apply (((equations h).2.stack (pins v (frame H.four))).stack (pins v (axis k))).smooth _
    (by simp)
  intro z
  obtain ⟨w,_,t,r,q⟩ := full h 0 ((z ∘ Sum.inl) ∘ Sum.inl)
    ((z ∘ Sum.inl) ∘ Sum.inr) (z (.inr ()))
  refine ⟨w,?_⟩
  funext i
  rcases i with (i|i)|⟨⟩
  · exact congrFun t i
  · exact congrFun r i
  exact q

end
end EPI.Incidence.Coble.MarkedSmooth
