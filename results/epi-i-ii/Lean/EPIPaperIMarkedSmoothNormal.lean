import EPIPaperIMarkedSmoothIsomorphism

/-! A normal-space criterion simultaneously controlling the germ, both obstruction kernels and the transverse slice. -/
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

variable {U V : Type*} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
variable {x : Motion K → U} {y : Motion K → V}

def Realizes (v : Ten → K × K) (f p : R K) (x : Motion K → U) (y : Motion K → V) : Prop :=
  Meets v f p ∧
  (∀ a b, ∃ w, x w = a ∧ y w = b) ∧
  (∀ w, Tangent v (locus K fast) w ↔ x w = 0) ∧
  (∀ w, Tangent v (locus K slow) w ↔ y w = 0) ∧
  ∀ τ : Fin 4 ↪ Ten, SmoothGerm (atMarks v) (common v τ) 1 ∧
    ∃ (k : Ten × Fin 2) (W : Submodule K (Motion K)) (e : W ≃ₗ[K] U),
      SmoothGerm (atMarks v) (sectionTen v τ k) 10 ∧
      (∀ w, w ∈ W ↔ Tangent v (sectionTen v τ k) w) ∧
      ∀ w : W, e w = x w.val ∧ y w.val = 0

def Charts (v : Ten → K × K) (f p : R K) :=
  ∀ τ : Fin 4 ↪ Ten, ∃ H k S, H.four = τ ∧ Adapted v f p H k S

theorem realizes [PerfectField K] (a : Charts v f p) (m : Function.Surjective (jointMap v f p))
    (j : U ≃ₗ[K] Coker v fast) (l : V ≃ₗ[K] Coker v slow)
    (q : ∀ w, j (x w) = Transverse.differential v fast f w)
    (r : ∀ w, l (y w) = Transverse.differential v slow p w) : Realizes v f p x y := by
  obtain ⟨H,k,S,_,h⟩ := a (Fin.castLEEmb (by decide))
  have c := meets h m
  refine ⟨c,?_,?_,?_,fun τ => ?_⟩
  · intro u b
    obtain ⟨w,g⟩ := m (j u,l b)
    exact ⟨w,j.injective ((q w).trans (congrArg Prod.fst g)),
      l.injective ((r w).trans (congrArg Prod.snd g))⟩
  · intro w
    rw [c.2.2.2.1,← q,j.map_eq_zero_iff]
  · intro w
    rw [c.2.2.2.2.1,← r,l.map_eq_zero_iff]
  obtain ⟨D,k',S',rfl,h'⟩ := a τ
  refine ⟨frame_curve h',k',space h',(fastIso h').trans j.symm,ten h',
    fun w => (tangent_ten h' w).symm,fun w => ?_⟩
  refine ⟨?_,l.injective ((r _).trans ((slow_zero h' w).trans (map_zero _).symm))⟩
  exact (congrArg j.symm (q w.val)).symm.trans (j.symm_apply_apply _)

end
end EPI.Incidence.Coble.MarkedSmooth
