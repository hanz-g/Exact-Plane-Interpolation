import EPI.TransverseIndependent

/-! Transversality of the two original marked-plane jet equations on the geometric generic fiber of the constructed formal arc. -/
namespace EPI.Incidence.Coble.Transverse
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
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
variable {X₀ z : Input → K} {dx : Motion K} {w₀ : Ten → D K × D K}
variable {s' : Data (D K)} {Y : Output → K}
variable {Q : Bin A} {W G : Levels → Bin A}
variable {D₀ : Ten → Bin A}
open Deform
variable {p' : Bin (D K)}
variable {v₁ : Ten → K × K} {v' v₁' : Ten → L × L}
variable {q' j' : R L} {α : K} {dx' : Motion K}
variable {B₀ : LocalData K}

structure MarkedResult (π : Place T K L) (x : Point K) (v : Ten → L × L)
    (f s : R L) : Prop where
  rigid : Rigidity.Rigid π x v
  fast_mem : f ∈ sections v fast
  fast_ne : f ≠ 0
  slow_actual : Actual v slow s
  slow_prime : Prime s
  onto : Function.Surjective (jointMap v f s)

theorem finish [CharZero K] [IsAlgClosed K] [IsAlgClosed L]
    {U : Input → L} {h : L} (n : h ≠ 0)
    (o : Onto h U) (p : MarkedPair π (site (point e)) (decode U).sites)
    (a : (decode U).sextic ∈ sections (decode U).sites J) (l : (decode U).sextic ≠ 0)
    (r : Rigidity.Rigid π (point e) (newMarks h U))
    (m : fastAt h U ∈ sections (newMarks h U) fast) (k : fastAt h U ≠ 0) :
    ∃ s, MarkedResult π (point e) (newMarks h U) (fastAt h U) s := by
  obtain ⟨u,q,b,w⟩ := choice p r.1.marks
  obtain ⟨c,t,z⟩ := slow_form (unchanged h U) a l b w
  obtain ⟨F,d,y⟩ := r.1.slow_prime
  obtain ⟨j,g⟩ := actual_of_one r.1.slow_dim d y t z
  exact ⟨_,r,m,k,j,g,independent o n b u c⟩

theorem marked [CharZero K] [IsAlgClosed K] [IsAlgClosed L]
    (e : FieldOfDefinition →+* K) (l : Equation (point e) F)
    (a : Aligned (point e) (direction u (affine F)))
    (b : Seed (point e) w r) (k : Center (point e) (affine F) u w g)
    (q : Function.Injective σ) (t : Solution (base (point e) (affine F) u w g) y) :
    ∃ s, MarkedResult (seriesPlace q) (point e) (marks σ y) (fastForm σ y) s := by
  have z := t.lifted k q
  have j := t.joint k q (affine_sextic e l).1 a
  have o := generic_onto q t (Smoothing.surjective e l a b k)
  exact finish (step_ne q) o z.marked z.sextic (z.special.ne (affine_sextic e l).1.nz)
    (Rigidity.rigid e l a k q t) j.section_mem j.nonzero

theorem geometric_marked [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K) :
    ∃ v f s, MarkedResult (standard K) (point e) v f s := by
  obtain ⟨F,z⟩ := sextic (opens e) (point_solves e)
  obtain ⟨_,_,_,_,y,a,b,k,t,_⟩ := simultaneous e z
  exact ⟨_,_,marked e z a b k (generic_inj K) t⟩

theorem complex_marked :
    ∃ v f s, MarkedResult (standard ℂ) (Marked.marked ℂ) v f s := geometric_marked _

end
end EPI.Incidence.Coble.Transverse
