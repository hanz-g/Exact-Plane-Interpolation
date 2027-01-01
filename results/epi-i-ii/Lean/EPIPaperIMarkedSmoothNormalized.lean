import EPIPaperIMarkedSmoothGenerators

/-! Over an arbitrary local test algebra, the determinantal condition is equivalent to a unique normalized lift. -/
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

variable {i : CoeffCol a} {M : Complement K a d} {b : Ten → P × P}
variable {z : CoeffCol a → P} {t : Fin d → P} {N : Complement P a d}
variable {ρ : P →+* K} {al : K →+* P}

theorem normalized {c : P} (e : IsUnit c) (s : Function.Bijective (block b i N)) :
    jump a b = ⊥ ↔ ∃! y, y i = c ∧ jetRows a b y = 0 := by
  obtain ⟨u,x,g⟩ := resolve s.2 c
  have r : jump a b = ⊥ ↔ x = 0 := by
    rw [g.ideal s e,Ideal.span_eq_bot]
    constructor
    · exact fun h => funext fun j => h _ ⟨j,rfl⟩
    rintro rfl _ ⟨j,rfl⟩
    rfl
  rw [r,← g.vanish s.1]
  refine ⟨?_,fun h => h.exists⟩
  rintro ⟨y,v,w⟩
  have j : Resolved b i N c y 0 := ⟨v,by rw [w,Matrix.mulVec_zero]⟩
  refine ⟨y,⟨v,w⟩,?_⟩
  rintro Y ⟨q,d⟩
  exact ((show Resolved b i N c Y 0 from
    ⟨q,by rw [d,Matrix.mulVec_zero]⟩).unique j s.1).1

theorem reduction (h : Panel v a i M) (m : f ∈ sections v a)
    (l : ∀ x, ρ (al x) = x) (r : reduceMarks ρ b = v)
    (q : z i = al (pack _ f i)) (s : jetRows a b z = 0) : ρ ∘ z = pack _ f := by
  have u : jetRows a v (ρ ∘ z) = 0 := by
    rw [← r,← jetRows_map,s]
    exact funext fun _ => map_zero _
  have j : Resolved v i M (pack _ f i) (ρ ∘ z) 0 :=
    ⟨by rw [Function.comp_apply,q,l],by rw [u,Matrix.mulVec_zero]⟩
  exact (j.unique (t':=0) (z':=pack _ f)
    ⟨rfl,by rw [rows_zero m,Matrix.mulVec_zero]⟩ h.bijective.1).1

end
end EPI.Incidence.Coble.MarkedSmooth
