import EPI.FastCurveDistribution

/-! An individual jet ideal lifts over a marked place without any assumptions on the other points. -/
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

theorem neg_shift (p : K × K) (f : R K) : shift (-p) (shift p f) = f := by
  have e : ((shift p).trans (shift (-p))).toAlgHom = AlgHom.id K (R K) := by
    apply MvPolynomial.algHom_ext
    intro i
    have q : markCoordinate (-p) i = -markCoordinate p i := by fin_cases i <;> rfl
    change shift (-p) (shift p (X i)) = X i
    rw [shift_X,map_add,shift_X,shift_C,q,map_neg,add_assoc,neg_add_cancel,add_zero]
  exact DFunLike.congr_fun e f

theorem lift_supported (π : Place T K L) (f : R K) :
    ∃ g, Coeff π f g ∧ g.support ⊆ f.support := by
  choose t l using fun i => lift_value π (f.coeff i)
  let y := ∑ i ∈ f.support, monomial i (t i)
  have a : Coeff π (∑ i ∈ f.support, monomial i (f.coeff i)) y :=
    (polynomialLink π).toLink.sum _ (fun i _ => Coeff.monomial' π _ (l i))
  rw [← f.as_sum] at a
  refine ⟨y,a,fun i b => ?_⟩
  by_contra h
  apply mem_support_iff.mp b
  unfold y
  rw [coeff_sum]
  exact sum_eq_zero fun j t => by rw [coeff_monomial,ite_eq_right
    (show j ≠ i from fun e => h (e ▸ t))]

theorem lift_order (u : Related π p₀.1 p₁.1) (v : Related π p₀.2 p₁.2)
    (l : f ∈ markedIdeal p₀ ^ m) : ∃ g ∈ markedIdeal p₁ ^ m, Coeff π f g := by
  obtain ⟨g,t,b⟩ := lift_supported π (shift p₀ f)
  have neg {a : K} {c : L} (r : Related π a c) : Related π (-a) (-c) := by
    simpa only [zero_sub] using (Related.zero π).sub r
  have a := t.translated (v:=fun _ => -p₀) (w:=fun _ => -p₁) (fun _ => ⟨neg u,neg v⟩) 0
  rw [neg_shift] at a
  refine ⟨_,?_,a⟩
  rw [marked_iff]
  intro i j h
  rw [show shift p₁ (shift (-p₁) g) = g by simpa using neg_shift (-p₁) g]
  exact notMem_support_iff.mp (fun w => mem_support_iff.mp (b w) ((marked_iff _ _ _).mp l i j h))

end
end EPI.Incidence.Coble.FastCurve
