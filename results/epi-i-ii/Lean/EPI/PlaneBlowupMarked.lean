import EPI.PlaneBlowupResolve

/-! Jacobian criterion in polynomial charts of the marked plane. Away from the exceptional lines we work with the full homogeneous equation, including the line at infinity. -/
namespace EPI.Incidence.Coble.PlaneBlowup
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ι : Type*} {n : ℕ}
variable {π : Place A K L} {τ : Place B K L} {a b : K} {x y : L}
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge EPIShared.ActualAtSitesMatrix
variable {u v w : Fin n → K} {U V W : Fin n → L} {c : L}
variable {f r : H n K} {g s : H n L} {q : R K} {q' : R L}
variable {p : K × K} {p' : L × L}
variable {d : ℕ} {F : H 3 K} {G : H 3 L} {P : Fin 3 → K} {P' : Fin 3 → L}
variable {e : FieldOfDefinition →+* K}
open EPI.Leading
variable {z : Fin 2 → K} {Z : Fin 2 → L} {j : R K} {j' : R L} {h : L}
variable {i a : Fin 2} {m : ℕ} {P₀ : Bin A} {b : A}
variable {w₀ v₀ : Fin 2 → K} {t₀ : K}
open EPIOneMarkedRees.Overlap.Fractions
variable {marks₀ : Ten → K × K} {a₀ : Div} {k : Ten}

def MarkedPoint (v : Ten → K × K) (P : Fin 3 → K) :=
  ∃ k, P 0 ≠ 0 ∧ P = P 0 • planePoint (v k)

def Over (v : Ten → K × K) (k : Ten) (i : Fin 2) (w : Fin 2 → K) :=
  ∀ j : Ten, j ≠ k → source (v k) i w ≠ markCoordinate (v j)

structure SmoothMarked (v : Ten → K × K) (a : Div) (q : R K) : Prop where
  actual : Actual v a q
  plane : ∀ P : Fin 3 → K, P ≠ 0 → Singular P (form a.1.toNat q) → MarkedPoint v P
  exceptional : ∀ k i w, w 0 = 0 → ¬ Singular w (strict (v k) i (ordersOf a k) q)

omit [Field K] in
theorem mark_pair (w : Fin 2 → K) : markCoordinate (w 0,w 1) = w := by
  funext k
  fin_cases k <;> rfl

theorem at_point (l : q.totalDegree ≤ d) (h : Singular z q) :
    Singular (planePoint (z 0,z 1)) (form d q) := by
  apply (proj_two (form_degree d q)).mp
  rw [affine_form l,mem_two,mark_pair]
  exact h

theorem SmoothMarked.affine (t : SmoothMarked marks₀ a₀ q) (h : Singular z q) :
    ∃ k, z = markCoordinate (marks₀ k) := by
  have l : q.totalDegree ≤ a₀.1.toNat := by rw [← t.actual.degree];omega
  obtain ⟨j,_,e⟩ := t.plane _ (fun r => one_ne_zero (congrFun r 0)) (at_point l h)
  rw [show planePoint (z 0,z 1) 0 = 1 from rfl,one_smul] at e
  refine ⟨j,funext fun i => ?_⟩
  fin_cases i
  · exact congrFun e 1
  exact congrFun e 2

theorem SmoothMarked.chart (t : SmoothMarked marks₀ a₀ q) (r : Over marks₀ k i w₀) :
    ¬ Singular w₀ (strict (marks₀ k) i (ordersOf a₀ k) q) := by
  intro g
  by_cases h : w₀ 0 = 0
  · exact t.exceptional _ _ _ h g
  obtain ⟨j,d⟩ := t.affine (descends (t.actual.order k).1 h g)
  exact r j (fun e => source_outside _ _ h (e ▸ d)) d

theorem SmoothMarked.native_chart (t : SmoothMarked marks₀ a₀ q)
    (r : Over marks₀ k i w₀) (y : NativeChart (marks₀ k) i)
    (b : radial (marks₀ k) i ^ ordersOf a₀ k * y = nativeCoeff (marks₀ k) i q) :
    ¬ Singular w₀ ((polynomialChart (marks₀ k) i).symm y) := by
  rw [(local_equation _ (t.actual.order k).1 y).mp b]
  exact t.chart r

end
end EPI.Incidence.Coble.PlaneBlowup
