import EPIPaperIMarkedSmoothJoint

/-! Smoothness on the unframed 20-dimensional base and the transverse scheme-theoretic intersection. -/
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

def Meets (v : Ten → K × K) (f p : R K) : Prop :=
  SmoothGerm (atMarks v) (locus K fast) 10 ∧
  SmoothGerm (atMarks v) (locus K slow) 19 ∧
  SmoothGerm (atMarks v) (locus K fast ⊔ locus K slow) 9 ∧
  (∀ w, Tangent v (locus K fast) w ↔ Transverse.differential v fast f w = 0) ∧
  (∀ w, Tangent v (locus K slow) w ↔ Transverse.differential v slow p w = 0) ∧
  Function.Surjective (jointMap v f p) ∧
  ∀ w, ∃ x y, Tangent v (locus K fast) x ∧ Tangent v (locus K slow) y ∧ w = x + y

theorem meets [PerfectField K] (h : Adapted v f p H k S)
    (m : Function.Surjective (jointMap v f p)) : Meets v f p := by
  obtain ⟨a,b⟩ := equations h
  have A := tangent_iff h.left h.fast_mem h.pivots.1
  have B := tangent_iff h.right h.slow_mem h.pivots.2
  refine ⟨a.smooth ?_ (by simp),b.smooth ?_ (by simp),
    (a.stack b).smooth ?_ (by simp),A,B,m,?_⟩
  · intro x
    obtain ⟨w,e,_⟩ := simultaneous h m x 0
    exact ⟨w,e⟩
  · intro y
    obtain ⟨w,_,e⟩ := simultaneous h m 0 y
    exact ⟨w,e⟩
  · intro z
    obtain ⟨w,u,t⟩ := simultaneous h m (z ∘ Sum.inl) (z ∘ Sum.inr)
    refine ⟨w,?_⟩
    funext j
    cases j with
    | inl i => exact congrFun u i
    | inr i => exact congrFun t i
  intro w
  obtain ⟨x,l⟩ := m (0,Transverse.differential v slow p w)
  refine ⟨x,w-x,(A x).mpr (congrArg Prod.fst l),(B _).mpr ?_,(add_sub_cancel _ _).symm⟩
  rw [map_sub,sub_eq_zero]
  exact (congrArg Prod.snd l).symm

end
end EPI.Incidence.Coble.MarkedSmooth
