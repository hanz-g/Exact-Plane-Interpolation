import EPI.SeamCenterMeetSheets

/-! The two curves have no common point on the normal bundle above an ordinary unmarked point of the sextic. -/
namespace EPI.Incidence.Coble.CenterMeet
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.Overlap EPI.Incidence.Coble.Normal EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.Torsion
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Bridge
variable {K L : Type*} [Field K] [Field L] {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
variable {m n : ℕ} {P Q F G : Bin A} {j h a b d u v : A}
variable {σ : A →+* B} {τ : B →+* R} {x y : B}

open Image
variable {e : FieldOfDefinition →+* K} {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q} {V : Cover Y s}
variable {ρ : Plane K →+* A} {k t : A} {S T : Expansion K m}

variable {i j l : Patch} {d : ℕ}

variable {z : Fin 2 → K} {a₀ b₀ : K} {g : Plane K}
variable {D : Expansion K 11} {E : Expansion K 1}

variable {D' : Expansion K 11} {E' : Expansion K 1}
variable {R₀ U : Levels → Bin K} {U' : Levels → Bin (Geometric K)}
variable {j' r' : Bin (Geometric K)}

variable {f g₀ : Bin K} {p : K × K} {r i₀ : Fin 2}

open FastCurve
variable {y₀ : Input → PowerSeries K} {P₀ : Fin 2 → Geometric K}
variable {F₀ : H 3 K} {O : Ten → Geometric K × Geometric K}
variable {X₀ : Fin 2 → Geometric K} {u₀ : Fin 2 → K}
variable {q₀ : Bin (Geometric K)} {c : Geometric K}

variable {J₀ : Ten} {r₀ : Fin 9}

theorem Origins.plane (l : Origins V y₀) (b : s.totalDegree ≤ 6) (i : Patch) :
    Normalized (swift V i) (gentle V i) (projected V.planeRows i) := by
  have a := l.solution.lifted V.center (generic_inj K)
  have k : q.totalDegree ≤ 67 := by
    rw [l.fast_eq]
    exact (mem_sections.mp (l.solution.fast_section V.center (generic_inj K)).1).1
  have d : Smoothing.Bounded (generic (genericMap K) y₀) := decode_bound (genericMap K ∘ y₀)
  have f := (of_coeff a.special).forms 6
  rw [recover_form V.sextic.degree] at f
  obtain ⟨g,h,n⟩ := l.offset
  have r := dehom_link (h.forms 6) i
  rw [form_empty,map_zero] at r
  refine ⟨same_base V i,PlaneOverlap.dehom _ i (ValuedArc.form 6
    (generic (genericMap K) y₀).sextic),projected (generic (genericMap K) y₀).layers i,_,
    ?_,fun j => dehom_link (sheet_link a.plane j) i,r,?_,?_⟩
  · rw [base_eq]
    exact dehom_link f i
  · rw [generic_fast V k,l.fast_eq,fastForm,form_stack d.degree _ d.layers,projected_stack]
    rfl
  rw [generic_slow V b,n,form_step,map_add,map_mul,PlaneOverlap.dehom_C]

theorem Origins.ordinary [CharZero K] [IsAlgClosed K]
    (l : Origins V y₀) (b : s.totalDegree ≤ 6) (i : Patch) (h : ¬ OnMark (point e) (vector z i))
    (p : eval z (residualBase (swift V i)) = 0) : Apart (swift V i) (gentle V i) z := by
  apply (l.plane b i).apart (base_ne V i) p
  rw [sheet_fiber]
  rw [base_eq,dehom_value] at p
  exact FastSmooth.ordinary e V.seed V.sextic h (chart_not_zero i z) p

end
end EPI.Incidence.Coble.CenterMeet
