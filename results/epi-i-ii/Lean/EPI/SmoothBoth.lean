import EPI.SmoothGeneric

/-! The geometric generic fiber of the same formal solution carries both classes. This also retains the actual degree-67 polynomial and its specialization to the line times the eleventh power of the sextic. -/
namespace EPI.Incidence.Coble.Smoothing
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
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
variable {z : Input → K} {dx : Motion K}

variable {j' : R L} {v' : Ten → L × L} {u' : Fin 2 → L} {w' : Levels → R L}
variable {dy : Levels → R K}


variable {dj : R K} {dw dg : Levels → R K} {a : Div}


variable {y : Input → PowerSeries K}

def fastForm (σ : PowerSeries K →+* L) (y : Input → PowerSeries K) :=
  assemble (generic σ y).sextic (σ PowerSeries.X) (generic σ y).layers

theorem Solution.fast_section (t : Solution (base x j u w g) y) (k : Center x j u w g)
    (a : Function.Injective σ) :
    fastForm σ y ∈ sections (marks σ y) fast ∧
      Coeff (seriesPlace a) (X 0 * j ^ 11) (fastForm σ y) := by
  have h := t.lifted k a
  have d := assembled_section (m:=11) h.first h.sextic h.layer_mem h.local_eq h.displacement
  rw [show 1+2*11 = 23 from rfl,fast_layer] at d
  refine ⟨d,?_⟩
  have b := assemble_coeff (m:=11) h.special h.plane h.parameter
  rw [assemble_zero,k.line] at b
  exact b

structure Joint (a : Function.Injective σ) (x : Point K) (j : R K)
    (y : Input → PowerSeries K) : Prop where
  cusp : CuspFiber (seriesPlace a) x (marks σ y)
  section_mem : fastForm σ y ∈ sections (marks σ y) fast
  nonzero : fastForm σ y ≠ 0
  special : Coeff (seriesPlace a) (X 0 * j ^ 11) (fastForm σ y)

theorem Solution.joint [CharZero K] [IsAlgClosed K] [IsAlgClosed L]
    (t : Solution (base (point e) j u w g) y) (k : Center (point e) j u w g)
    (a : Function.Injective σ) (b : Actual (site (point e)) J j)
    (l : Aligned (point e) (direction u j)) : Joint a (point e) j y := by
  obtain ⟨m,h⟩ := t.fast_section k a
  exact ⟨(t.curves k a b l).2,m,h.ne (mul_ne_zero (X_ne_zero _) (pow_ne_zero _ b.nz)),h⟩

theorem simultaneous [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K)
    (l : Equation (point e) F) :
    ∃ (u : Fin 2 → K) (w r g : Levels → R K) (y : Input → PowerSeries K),
      Aligned (point e) (direction u (affine F)) ∧ Seed (point e) w r ∧
      Center (point e) (affine F) u w g ∧ Solution (base (point e) (affine F) u w g) y ∧
      Joint (generic_inj K) (point e) (affine F) y := by
  obtain ⟨u,w,r,g,a,b,k⟩ := center_data e l
  obtain ⟨y,t⟩ := solve e l a b k
  exact ⟨u,w,r,g,y,a,b,k,t,t.joint k _ (affine_sextic e l).1 a⟩

theorem geometric_pair [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K) :
    ∃ v : Ten → Geometric K × Geometric K,
      Effective v fast ∧ CuspFiber (standard K) (point e) v := by
  obtain ⟨F,z⟩ := sextic (opens e) (point_solves e)
  obtain ⟨_,_,_,_,y,_,_,_,_,h⟩ := simultaneous e z
  exact ⟨_,⟨by decide,_,h.section_mem,h.nonzero⟩,h.cusp⟩

theorem complex_pair :
    ∃ v : Ten → Geometric ℂ × Geometric ℂ,
      Effective v fast ∧ CuspFiber (standard ℂ) (Marked.marked ℂ) v :=
  geometric_pair _

end
end EPI.Incidence.Coble.Smoothing
