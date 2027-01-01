import EPI.FastCurveReduction

/-! Degree, order, and proportionality under integral reduction. Nonzero reductions of proportional equations remain associated. -/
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

theorem degree_le (t : Coeff π f f') : f.totalDegree ≤ f'.totalDegree := by
  apply Finset.sup_le
  intro i h
  exact Finset.le_sup (f:=Finsupp.degree)
    (show i ∈ f'.support from mem_support_iff.mpr ((t i).ne (mem_support_iff.mp h)))

theorem order_le (t : Coeff π f f') (u : Related π p₀.1 p₁.1) (v : Related π p₀.2 p₁.2)
    (m : f' ∈ markedIdeal p₁ ^ n) : f ∈ markedIdeal p₀ ^ n := by
  rw [marked_iff] at m ⊢
  have a := t.translated (v:=fun _ => p₀) (w:=fun _ => p₁) (fun _ => ⟨u,v⟩) 0
  intro i j l
  exact (a _).unique (by rw [m i j l];exact .zero _)

theorem reduce_mem (t : Coeff π f f') (h : MarkedPair π v v')
    (l : f' ∈ sections v' a) : f ∈ sections v a :=
  mem_sections.mpr ⟨(degree_le t).trans (mem_sections.mp l).1,
    fun i => order_le t (h i).1 (h i).2 ((mem_sections.mp l).2 i)⟩

theorem same_line (t : Coeff π f f') (l : Coeff π p p')
    (z : p ≠ 0) (r : f' = c' • p') : ∃ c : K, f = c • p := by
  obtain ⟨i,b⟩ := Function.ne_iff.mp (show (fun i => p.coeff i) ≠ fun _ => 0 from
    fun h => z (by ext i;rw [congrFun h i];rfl))
  have h := (t i).mul ((l i).inv b)
  rw [r,AddMonoidAlgebra.coeff_smul,Finsupp.smul_apply,smul_eq_mul,mul_assoc,mul_inv_cancel₀ ((l i).ne b),mul_one] at h
  have y := (polynomialLink π).smul h l
  rw [← r] at y
  exact ⟨_,by ext j;exact (t j).unique (y j)⟩

end
end EPI.Incidence.Coble.FastCurve
