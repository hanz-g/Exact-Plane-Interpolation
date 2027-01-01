import EPIPaperIFiniteSymbolKernels
import EPIPaperIFiniteArcDescent

/-! A finite-order form of Paper I, Lemma 3.1. The ordinary generic
dimension is bounded by a difference of nullities. That difference
is itself bounded by the two restrictions of one residual section. -/
namespace EPI.Incidence.Coble.TwoWeights
open EPI.Incidence.Coble.Normal FastCurve PowerSeries Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K]
open Marked hiding X
open BiranII EPIOneMarkedRees EPI.PolynomialJet EPIShared.ActualAtSitesMatrix
open Image Bridge Smoothing Seam MarkedSlice IntegralSpecialization
variable {D : Div} {v : Ten → K × K} {b : Ten → PowerSeries K × PowerSeries K}
variable {x y g : coeffRing K} {q p a c w : ℕ}
variable {f s r : R K}
open EPIPaperI.ActualInitialWeightIdeals
variable {A B : Div}

theorem residues_linked (d : 0 ≤ D.1) (v₀ : reduceMarks constantCoeff b = v)
    (X : Actual v A (fibre K x)) (Y : Actual v B (fibre K y))
    (cop : IsRelPrime (fibre K x) (fibre K y))
    (hq : 0 < q) (hp : 0 < p) (ha : 0 < a) (hc : 0 < c)
    (F : symbols D b x y q p a c (q*a-1) = ⊥)
    (S : symbols D b y x p q c a (p*c-1) = ⊥)
    (wf : q*a ≤ w) (ws : p*c ≤ w) :
    finrank K (residues D b w) ≤ finrank K (both v (D - (a • A + c • B)) (fibre K x) (fibre K y)
      (topImages D b x y p a c hq) (topImages D b y x q c a hp)) := by
  let T := D - (a • A + c • B)
  let N := (fibre K x)^a * (fibre K y)^c
  let L : sections v T →ₗ[K] R K := (LinearMap.mulLeft K N).comp (sections v T).subtype
  let M := both v (D - (a • A + c • B)) (fibre K x) (fibre K y)
      (topImages D b x y p a c hq) (topImages D b y x q c a hp)
  have sub : residues D b w ≤ M.map L := by
    intro g hg
    have sec := residues_le_sections D b w hg
    obtain ⟨z,hz,e⟩ := (mem_residues _).mp hg
    obtain ⟨r,hr,f,s⟩ := finite_force X.nz Y.nz cop hq hp ha hc F S wf ws ⟨z,hz⟩
    have ge : g = (fibre K x)^a * (fibre K y)^c * r := e.symm.trans hr
    rw [v₀,ge] at sec
    exact ⟨⟨r,section_cancel d X Y sec⟩,⟨f,s⟩,ge.symm⟩
  exact (Submodule.finrank_mono sub).trans (Submodule.finrank_map_le L M)

theorem two_kernels (d : 0 ≤ D.1) (v₀ : reduceMarks constantCoeff b = v)
    (X : Actual v A (fibre K x)) (Y : Actual v B (fibre K y))
    (cop : IsRelPrime (fibre K x) (fibre K y))
    (hq : 0 < q) (hp : 0 < p) (ha : 0 < a) (hc : 0 < c)
    (F : finrank K (highRows D b x q (q*a-1)) = finrank K (testRows D b x y q p a c (q*a-1)))
    (S : finrank K (highRows D b y p (p*c-1)) = finrank K (testRows D b y x p q c a (p*c-1)))
    (wf : q*a ≤ w+1) (ws : p*c ≤ w+1) :
    genericDim (ordersOf D) (D.1.toNat+1) ≤ increment D b w ∧
      increment D b w ≤ finrank K (both v (D - (a • A + c • B)) (fibre K x) (fibre K y)
      (topImages D b x y p a c hq) (topImages D b y x q c a hp)) := by
  rw [increment_eq]
  exact ⟨lower_approx D b _, residues_linked d v₀ X Y cop hq hp ha hc
    ((symbol_test _ _ _ _ _ _ _ _ _).mpr F)
    ((symbol_test _ _ _ _ _ _ _ _ _).mpr S) wf ws⟩

end
end EPI.Incidence.Coble.TwoWeights
