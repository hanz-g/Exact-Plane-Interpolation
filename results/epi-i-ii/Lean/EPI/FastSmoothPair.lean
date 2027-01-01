import EPI.FastSmoothAllCharts

/-! On the same geometric generic fiber both prime members are nonsingular in the polynomial Rees charts. The marked formal coordinates and the exact slow singular locus are retained. -/
namespace EPI.Incidence.Coble.FastSmooth
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup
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
variable {m : ℕ} {D : Fin (m+1) → H n K} {E : Fin (m+1) → H n L}
variable {t : K} {k : Fin n}
variable {x₀ : Point K} {r₀ w₁ : Levels → R K} {y₀ : Fin 2 → K}
variable {A₀ B₀ C₀ D₀ k₀ k₁ : K} {q₀ Q₀ : Bin K}
variable {w₂ g₂ : Levels → R L} {g₁ : Levels → R K}
variable {old moved : Ten → L × L} {S : Fin 3 → L}
variable {i₀ : Fin 2} {p₁ : K × K} {w₀ v₀ : Fin 2 → K}
variable {t₁ : Deformation π}
variable {k₁₀ : Ten}
variable {j₀ : Levels}
variable {s₀ : Data K} {s₁ : Data L} {i : Fin 2}
variable {H₀ : Bin K} {Y₀ : Fin 2 → Bin K}
variable {f₀ : R K} {s t₀ : Rat K} {W₀ : Levels → R K}
variable {y : Input → PowerSeries K} {M : Model K}

structure SmoothPair (π : Place A K L) (x : Point K) (v : Ten → L × L)
    (f s : R L) : Prop extends SmoothSlow π x v f s where
  fast_smooth : SmoothMarked v fast f

theorem solution_smooth [CharZero K] [IsAlgClosed K] (m : Model K)
    (e : FieldOfDefinition →+* K)
    (l : Equation (point e) F) (a : Aligned (point e) (direction z (affine F)))
    (d : Seed (point e) w₁ r₀) (k : Center (point e) (affine F) z w₁ g₁)
    (t : Solution (base (point e) (affine F) z w₁ g₁) y) :
    ∃ s, SmoothPair (standard K) (point e) (marks (genericMap K) y) (fastForm (genericMap K) y) s := by
  obtain ⟨s,p⟩ := solution_nodes m e l a d k t
  refine ⟨s,smooth_slow p,?_⟩
  exact (ofSolution m e l a d k t).smooth p.fast_actual (m.marks p.rigid.1.marks)

theorem geometric_smooth_pair [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K) :
    ∃ v f s, SmoothPair (standard K) (point e) v f s := by
  obtain ⟨m⟩ := model_exists K
  obtain ⟨F,z⟩ := sextic (opens e) (point_solves e)
  obtain ⟨_,_,_,_,_,a,d,b,t,_⟩ := simultaneous e z
  exact ⟨_,_,solution_smooth m e z a d b t⟩

theorem complex_smooth_pair :
    ∃ v f s, SmoothPair (standard ℂ) (Marked.marked ℂ) v f s := geometric_smooth_pair _

end
end EPI.Incidence.Coble.FastSmooth
