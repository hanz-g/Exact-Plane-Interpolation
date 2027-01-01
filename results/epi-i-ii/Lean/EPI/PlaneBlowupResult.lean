import EPI.PlaneBlowupMarked

/-! The slow member is nonsingular in the marked blowup charts, on the same geometric generic fiber as the prime and formal-disk conclusions. -/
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

theorem slow_smooth (h : Actual marks₀ slow q) (n : NineNodes marks₀ q) :
    SmoothMarked marks₀ slow q := by
  refine ⟨h,fun P r l => ?_,fun j i w t => ?_⟩
  · obtain ⟨a,_,v⟩ := (n.singular P r).mp l
    exact ⟨a,v⟩
  have o := h.order j
  by_cases e : j = 0
  · subst j
    exact simple o i t
  have l : ordersOf slow j = 2 := by simp [ordersOf,slow,systemClass,e]
  rw [l] at o ⊢
  exact node o.1 (n.nondegenerate _ e) i t

structure SmoothSlow (π : Place A K L) (x : Point K) (v : Ten → L × L)
    (f s : R L) : Prop extends NodalPair π x v f s where
  smooth : SmoothMarked v slow s

theorem smooth_slow {x : Point K} {v : Ten → L × L} {f s : R L} (t : NodalPair π x v f s) :
    SmoothSlow π x v f s :=
  ⟨t,slow_smooth t.slow_actual t.nodes⟩

theorem geometric_smooth_slow [IsAlgClosed K] [CharZero K] (e : FieldOfDefinition →+* K) :
    ∃ v f s, SmoothSlow (standard K) (point e) v f s := by
  obtain ⟨v,f,s,t⟩ := geometric_nodes e
  exact ⟨v,f,s,smooth_slow t⟩

theorem complex_smooth_slow :
    ∃ v f s, SmoothSlow (standard ℂ) (Marked.marked ℂ) v f s := geometric_smooth_slow _

end
end EPI.Incidence.Coble.PlaneBlowup
