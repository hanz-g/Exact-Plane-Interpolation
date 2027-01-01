import EPIPaperIMarkedSmoothFrame
import EPIPaperIMarkedSmoothOneColumn

/-! Full ambient and framed dimensions. The extra coordinate cuts the common curve transversely down to a smooth zero-dimensional germ. -/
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

theorem ambient_space [PerfectField K] (v : Ten → K × K) :
    SmoothGerm (atMarks v) ⊥ 20 := by
  have h : Rows v ⊥ (fun _ => (0 : Fin 0 → K)) := by
    refine ⟨0,by simp [extend],fun _ j => Fin.elim0 j⟩
  exact h.smooth (fun _ => ⟨0,Subsingleton.elim _ _⟩) (by simp)

structure Framed (v : Ten → K × K) (τ : Fin 4 ↪ Ten) (k : Ten × Fin 2) : Prop where
  ambient : SmoothGerm (atMarks v) (frames v τ) 12
  swift : SmoothGerm (atMarks v) (locus K fast ⊔ frames v τ) 2
  gentle : SmoothGerm (atMarks v) (locus K slow ⊔ frames v τ) 11
  curve : SmoothGerm (atMarks v) (common v τ) 1
  slice : SmoothGerm (atMarks v) (sectionTen v τ k) 10
  point : SmoothGerm (atMarks v) (common v τ ⊔ mark v k) 0

theorem framed [PerfectField K] (h : Adapted v f p H k S) :
    Framed v H.four k := by
  obtain ⟨a,b⟩ := equations h
  have c := pins v (frame H.four)
  refine ⟨c.smooth (any_frame _) (by simp),(a.stack c).smooth ?_ (by simp),
    (b.stack c).smooth ?_ (by simp),frame_curve h,ten h,
    (((a.stack b).stack c).stack (pins v (axis k))).smooth ?_ (by simp)⟩
  · intro z
    obtain ⟨w,t,_,r,_⟩ := full h (z ∘ Sum.inl) 0 (z ∘ Sum.inr) 0
    refine ⟨w,funext ?_⟩
    rintro (j|j)
    · exact congrFun t j
    exact congrFun r j
  · intro z
    obtain ⟨w,_,t,r,_⟩ := full h 0 (z ∘ Sum.inl) (z ∘ Sum.inr) 0
    refine ⟨w,funext ?_⟩
    rintro (j|j)
    · exact congrFun t j
    exact congrFun r j
  intro z
  obtain ⟨w,x,y,r,t⟩ := full h (((z ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl)
    (((z ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr) ((z ∘ Sum.inl) ∘ Sum.inr) (z (.inr ()))
  refine ⟨w,funext ?_⟩
  rintro (((j|j)|j)|⟨⟩)
  · exact congrFun x j
  · exact congrFun y j
  · exact congrFun r j
  exact t

end
end EPI.Incidence.Coble.MarkedSmooth
