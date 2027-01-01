import EPI.MarkedMeetSeries

/-! A simple crossing over the residue field lifts, together with its nonzero Jacobian, in the fixed geometric generic fiber. -/
namespace EPI.Incidence.Coble.MarkedMeet
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup
open EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ι : Type*} {n : ℕ}
variable {π : Place A K L} {τ : Place B K L} {a b : K} {x y : L}
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge
variable {u v w : Fin n → K} {U V W : Fin n → L} {c : L}
variable {f r : H n K} {g s : H n L} {q : R K} {q' : R L}
variable {p : K × K} {p' : L × L}
variable {d : ℕ} {F : H 3 K} {G : H 3 L} {P : Fin 3 → K} {P' : Fin 3 → L}
variable {e : FieldOfDefinition →+* K}
open EPI.Leading
variable {z : Fin 2 → K} {Z : Fin 2 → L} {j : R K} {j' : R L} {h : L}
variable {m : ℕ} {w₀ : Fin 2 → K} {Z₀ : Fin 2 → L}
variable {ζ ξ : Fin 2 → PowerSeries K} {Q : MvPolynomial (Fin n) (PowerSeries K)}
variable {y₁ y₂ : Fin n → PowerSeries K}
open EPI.Incidence.Implicit

variable {Q₁ Q₂ : MvPolynomial (Fin 2) (PowerSeries K)}
variable {q₁ q₂ : R (Geometric K)}

theorem specialize_tangent (l : Linked π f g) (l' : Linked π r s)
    (t : At π u U) (e : FastSmooth.Tangent U g s) :
    FastSmooth.Tangent u f r := by
  intro i j
  have h := ((l'.partialAt i).val t).mul ((l.partialAt j).val t)
  rw [e i j] at h
  exact h.unique (((l'.partialAt j).val t).mul ((l.partialAt i).val t))

theorem cross_det (ha : a ≠ 0) (hb : b ≠ 0)
    (d : ∀ v, Image.diff 0 q v = a * v 1)
    (e : ∀ v, Image.diff 0 j v = b * v 0) : ¬ FastSmooth.Tangent 0 q j := by
  intro k
  have r := k 0 1
  simp only [← diff_at_basis,d,e,Pi.single_apply] at r
  exact (mul_ne_zero hb ha) (by simpa using r)

theorem cross_surj (ha : a ≠ 0) (hb : b ≠ 0)
    (d : ∀ v, Image.diff 0 (MvPolynomial.map PowerSeries.constantCoeff Q₁) v = a * v 1)
    (e : ∀ v, Image.diff 0 (MvPolynomial.map PowerSeries.constantCoeff Q₂) v = b * v 0) :
    OntoRows ![Q₁,Q₂] 0 := by
  intro y
  refine ⟨![y 1/b,y 0/a],?_⟩
  funext i
  fin_cases i <;> simp [d,e,mul_div_cancel₀ _ ha,mul_div_cancel₀ _ hb]

theorem lift_cross (l : Linked (standard K) q q₁) (l' : Linked (standard K) j q₂)
    (v : eval 0 q = 0) (w : eval 0 j = 0)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (d : ∀ u, Image.diff 0 q u = a * u 1)
    (e : ∀ u, Image.diff 0 j u = b * u 0) :
    ∃ Z, At (standard K) 0 Z ∧ eval Z q₁ = 0 ∧ eval Z q₂ = 0 ∧
      ¬ FastSmooth.Tangent Z q₁ q₂ := by
  obtain ⟨Q,rfl,rfl⟩ := l
  obtain ⟨J,rfl,rfl⟩ := l'
  obtain ⟨y,m,k⟩ := solve_rows (cross_surj (Q₁:=Q) (Q₂:=J) ha hb d e) (by
    intro i
    fin_cases i
    · exact v
    · exact w)
  have t : At (standard K) 0 (genericMap K ∘ y) := fun i => ⟨y i,congrFun m i,rfl⟩
  refine ⟨_,t,?_,?_,fun h => cross_det ha hb d e
    (specialize_tangent (.fixed _ Q) (.fixed _ J) t h)⟩
  · change eval (genericMap K ∘ y) (MvPolynomial.map (genericMap K) Q) = 0
    rw [← MvPolynomial.map_eval,show eval y Q = 0 from k 0,map_zero]
  · change eval (genericMap K ∘ y) (MvPolynomial.map (genericMap K) J) = 0
    rw [← MvPolynomial.map_eval,show eval y J = 0 from k 1,map_zero]

end
end EPI.Incidence.Coble.MarkedMeet
