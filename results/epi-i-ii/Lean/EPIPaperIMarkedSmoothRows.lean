import EPIPaperIMarkedSmoothVelocity

/-! Local generators with a prescribed differential. Combining rows corresponds to scheme-theoretic intersection. -/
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

def Rows (v : Ten → K × K) (J : Ideal (Ambient K)) (d : Motion K → ι → K) : Prop :=
  ∃ g : ι → Base v, extend (atMarks v) J = Ideal.span (Set.range g) ∧
    ∀ w i, move v w (g i) = eps (d w i)

def stack (x : Motion K → ι → K) (y : Motion K → κ → K) (w : Motion K) :=
  Sum.elim (x w) (y w)

variable {J L : Ideal (Ambient K)} {x : Motion K → ι → K} {y : Motion K → κ → K}

theorem Rows.stack (h : Rows v J x) (l : Rows v L y) :
    Rows v (J ⊔ L) (MarkedSmooth.stack x y) := by
  obtain ⟨g,e,m⟩ := h
  obtain ⟨f,u,t⟩ := l
  refine ⟨Sum.elim g f,?_,fun w i => ?_⟩
  · change extend _ (J ⊔ L) = _
    rw [extend,Ideal.map_sup]
    change extend _ _ ⊔ extend _ _ = _
    rw [e,u,← Ideal.span_union]
    congr 1
    ext a
    constructor
    · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
      · exact ⟨.inl i,rfl⟩
      exact ⟨.inr i,rfl⟩
    rintro ⟨i|i,rfl⟩
    · exact Or.inl ⟨i,rfl⟩
    exact Or.inr ⟨i,rfl⟩
  cases i with
  | inl j => exact m w j
  | inr j => exact t w j

theorem Rows.smooth [Fintype ι] [PerfectField K] (h : Rows v J x)
    (u : Function.Surjective x) {n : ℕ} (d : n + Fintype.card ι = 20) :
    SmoothGerm (atMarks v) J n := by
  obtain ⟨g,e,m⟩ := h
  have q : Parameters (atMarks v) J g := by
    refine ⟨e,fun z => ?_⟩
    obtain ⟨w,rfl⟩ := u z
    exact ⟨move v w,move_red w,m w⟩
  exact q.open_smooth (atMarks_surj v) (d.trans ambient_count.symm)

end
end EPI.Incidence.Coble.MarkedSmooth
