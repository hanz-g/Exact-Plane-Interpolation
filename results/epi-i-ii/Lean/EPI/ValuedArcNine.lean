import EPI.ValuedArcConstruct

/-! Complete singular locus of the slow plane sextic in the geometric generic fiber. Exactly the nine prescribed double points remain, each with invertible Hessian. -/
namespace EPI.Incidence.Coble.ValuedArc
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.FastCurve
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
variable {old moved : Ten → L × L} {s' : R L}

structure NineNodes (moved : Ten → L × L) (s : R L) : Prop where
  singular : ∀ P : Fin 3 → L, P ≠ 0 → (Singular P (form 6 s) ↔
    ∃ i : Ten, i ≠ 0 ∧ P 0 ≠ 0 ∧ P = P 0 • planePoint (moved i))
  nondegenerate : ∀ i : Ten, i ≠ 0 → Nondeg (markCoordinate (moved i)) s

variable [CharZero K]

theorem Pencil.center (t : Pencil π e F old moved j' q' c) (i : Ten) :
    Nondeg (markCoordinate (site (point e) i)) (affine F) :=
  nondeg_of_split (split_polar e t.equation i)

theorem Pencil.first (t : Pencil π e F old moved j' q' c) (l : Normalizes π)
    (y : At π (markCoordinate (site (point e) 0)) (markCoordinate p')) :
    ¬ Singular (markCoordinate p') (j' + c • (q'*q')) := by
  obtain ⟨q,m,w⟩ := t.perturbation
  exact (t.center 0).smooth l t.linked m (mark_coord t.before 0) y
    (mem_two.mp ((mem_sections.mp t.double).2 0)) w t.nonzero

omit [CharZero K] in
theorem slow_double (t : s' ∈ sections moved slow) {i : Ten} (a : i ≠ 0) :
    s' ∈ markedIdeal (moved i) ^ 2 := by
  have q := (mem_sections.mp t).2 i
  rwa [show ordersOf slow i = 2 by simp [ordersOf,slow,systemClass,a]] at q

theorem Pencil.determine (t : Pencil π e F old moved j' q' c) (l : Normalizes π)
    (i : Ten) (y : At π (markCoordinate (site (point e) i)) (markCoordinate p'))
    (a : Singular (markCoordinate p') (j' + c • (q'*q'))) :
    i ≠ 0 ∧ p' = moved i := by
  have n : i ≠ 0 := by rintro rfl;exact t.first l y a
  have s := (t.center i).unique l t.limit y (mark_coord t.after i) a.2
    (mem_two.mp (slow_double t.member n)).2
  exact ⟨n,Prod.ext (congrFun s 0) (congrFun s 1)⟩

theorem Pencil.nine (t : Pencil π e F old moved j' q' c) (l : Normalizes π) :
    NineNodes moved (j' + c • (q'*q')) := by
  refine ⟨fun P k => ?_,fun i _ => (t.center i).generic l t.limit (mark_coord t.after i)⟩
  constructor
  · intro z
    obtain ⟨i,p,y,a,w,g⟩ := t.projection l k z
    obtain ⟨n,rfl⟩ := t.determine l i y a
    exact ⟨i,n,w,g⟩
  rintro ⟨i,n,_,g⟩
  have y : Singular (planePoint (moved i)) (form 6 (j' + c • (q'*q'))) := by
    apply (proj_two (form_degree 6 _)).mp
    rw [affine_form (show (j' + c • (q'*q')).totalDegree ≤ 6 from (mem_sections.mp t.member).1)]
    exact slow_double t.member n
  exact (congrArg (fun R => Singular R (form 6 (j' + c • (q'*q')))) g).mpr (y.scale (form_degree ..) (P 0))

end
end EPI.Incidence.Coble.ValuedArc
