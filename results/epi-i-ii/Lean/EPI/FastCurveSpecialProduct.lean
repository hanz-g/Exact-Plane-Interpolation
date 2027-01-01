import EPI.FastCurveFactors

/-! A decomposition on the geometric generic fiber forces normalized sections with a product specializing to the original line times the eleventh power. -/
namespace EPI.Incidence.Coble.FastCurve
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge EPIShared.ActualAtSitesMatrix
variable {K L : Type*} [Field K] [Field L] {A B T : Type*} [CommRing A] [CommRing B] [CommRing T]
variable {x : Point K} {e : FieldOfDefinition →+* K} {v : Ten → K × K}
variable {f p q j : R K} {m n d : ℕ} {u : Fin 2 → K} {F : H 3 K}
variable {P : Bin A} {h : A} {U : Fin 2 → A}
variable {w r g : Levels → R K} {ι : Type*} {l : ι → ℕ}
variable {b c : Data A} {s : Data K} {t : Data L}
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {π : Place T K L} {arc : Arc π} {σ : PowerSeries K →+* L} {φ : K →+* L}
variable {y : Input → PowerSeries K} {a : Div} {h₀ : K} {p₀ : K × K}
variable {v' : Ten → L × L} {f' p' j' : R L} {a' : Div}
variable {b₀ : ℕ} {c₀ : K} {c' : L} {p₁ : L × L}
variable {v₀ : Ten → Geometric K × Geometric K}
variable {M : Type*} [Field M]

def SpecializesTo (π : Place T K L) (v' : Ten → L × L) (a : Div) (f : R K) : Prop :=
  ∃ f' ∈ sections v' a, Coeff π f f'

theorem remove_unit (z : IsUnit p) (h : SpecializesTo π v' a (p * f)) :
    SpecializesTo π v' a f := by
  obtain ⟨g,l,t⟩ := h
  have e := totalDegree_eq_zero_iff_eq_C.mp (unit_degree z)
  have b : p.coeff 0 ≠ 0 := fun r => z.ne_zero (e.trans (by rw [r,map_zero]))
  obtain ⟨u,r⟩ := lift_value π ((p.coeff 0)⁻¹)
  have k := (polynomialLink π).smul r t
  rw [show p * f = p.coeff 0 • f by rw [MvPolynomial.smul_eq_C_mul,← e],inv_smul_smul₀ b] at k
  exact ⟨_,(sections v' a).smul_mem u l,k⟩

theorem multiply {q' : R L} (h : h0 v' fast = 1) (l : q' ∈ sections v' fast)
    (t : Coeff π q q') (z : q ≠ 0) (b : f' ∈ sections v' a)
    (r : p' ∈ sections v' a') (s : 0 ≤ a.1) (s' : 0 ≤ a'.1)
    (y : Coeff π f f') (x : Coeff π p p') (k : fast = a+a') :
    ∃ c : K, f * p = c • q := by
  rw [h0_eq (by decide : 0 ≤ fast.1)] at h
  have u : Submodule.span L {q'} = sections v' fast := by
    apply Submodule.eq_of_le_of_finrank_le (by rw [Submodule.span_singleton_le_iff_mem];exact l)
    rw [h,finrank_span_singleton (t.ne z)]
  have d := sections_mul s s' b r
  rw [← k,← u,Submodule.mem_span_singleton] at d
  obtain ⟨c,w⟩ := d
  exact same_line ((polynomialLink π).mul y x) t z w.symm

end
end EPI.Incidence.Coble.FastCurve
