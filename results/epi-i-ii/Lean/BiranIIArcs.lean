import BiranIISeparation
import BiranIIChartOpen

/-! Regular functions on a labelled configuration are represented by
    polynomials in the pullbacks to its factors. No independence of the
    generators as elements of the configuration ring is asserted. -/
namespace BiranII
open MvPolynomial
noncomputable section
variable {K A S U ι : Type*} [Field K] [CommRing A] [CommRing S]
  [Algebra K A] [Algebra K S] (ev : U → A →ₐ[K] K)

abbrev CoordRing (K A ι : Type*) [Field K] := MvPolynomial (ι × A) K

def chartEval (x : ι → U) : CoordRing K A ι →+* K :=
  (aeval (fun z : ι × A => ev (x z.1) z.2) : CoordRing K A ι →ₐ[K] K).toRingHom

def chartArc (K : Type*) [Field K] [Algebra K A] [Algebra K S] (σ : ι → A →ₐ[K] S) :
    CoordRing K A ι →+* S :=
  (aeval (fun z : ι × A => σ z.1 z.2) : CoordRing K A ι →ₐ[K] S).toRingHom

theorem chart_eval_x (x : ι → U) (i : ι) (a : A) :
    chartEval ev x (X (i,a)) = ev (x i) a := aeval_X _ _

theorem chart_arc_x (σ : ι → A →ₐ[K] S) (i : ι) (a : A) :
    chartArc K σ (X (i,a)) = σ i a := aeval_X _ _

theorem chart_density [Fintype ι] [Nonempty U]
    (h : ∀ a, (∀ p, ev p a = 0) → a = 0)
    (σ : ι → A →ₐ[K] S) (P : CoordRing K A ι)
    (hp : ∀ x : ι → U, chartEval ev x P = 0) : chartArc K σ P = 0 := by
  classical
  obtain ⟨u⟩ := ‹Nonempty U›
  have e := mixed_zero ev h σ P hp Finset.univ (fun _ => u)
  have q : mixedValues ev σ Finset.univ (fun _ => u) = (fun z : ι × A => σ z.1 z.2) := by
    funext z
    simp only [mixedValues,Finset.mem_univ,ite_true]
  rw [q] at e
  exact e

end
end BiranII
