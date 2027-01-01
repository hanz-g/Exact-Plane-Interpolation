import EPI.SeamCenterMeetPlane

/-! The right-pole argument on the two branches over each of the nine stationary marks. -/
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

set_option maxRecDepth 6500 in
theorem Origins.old (l : Origins V y₀) (r : Fin 9) (i : Fin 2) :
    Normalized (Y.old r i) (V.slow.old r i) (oldLayer (site (point e) (indexOf r)) i V.planeRows) := by
  let g := generic (genericMap K) y₀
  have a := l.solution.lifted V.center (generic_inj K)
  have c := mark_coord a.marked (indexOf r)
  have n := index_ne r
  have b : v₀ (indexOf r) = g.sites (indexOf r) := by
    rw [l.marks_eq]
    exact Function.update_of_ne n _ _
  have t := (mem_sections.mp (l.solution.fast_section V.center (generic_inj K)).1).2 (indexOf r)
  rw [show ordersOf fast (indexOf r) = 21 by simp [ordersOf,fast,systemClass,n],
    ← l.marks_eq,b] at t
  have d : g.sextic ∈ markedIdeal (g.sites (indexOf r)) ^ 2 := (mem_sections.mp a.sextic).2 _
  have k (j : Levels) : g.layers j ∈ markedIdeal (g.sites (indexOf r)) ^ (2*j.val-1) :=
    other_order (a.layer_mem j) n
  obtain ⟨u,x,y⟩ := l.offset
  have v := strict_link c x 2 i
  rw [strict_empty] at v
  refine ⟨(V.slow.old_eq r i).base,strict (g.sites (indexOf r)) i 2 g.sextic,
    oldLayer (g.sites (indexOf r)) i g.layers,_,?_,old_link a.plane i c,v,?_,?_⟩
  · change Linked _ (specialBase (Y.old r i)) _
    rw [V.centers.old_base]
    exact strict_link c (of_coeff a.special) _ _
  · refine (Y.at_old r i).equation.trans ?_
    rw [FastContacts.oldCurve,b,l.fast_eq]
    exact old_stack t d i k
  refine (V.slow.old_eq r i).member.trans ?_
  rw [SlowContacts.oldCurve,b,y,strict_step]

theorem Origins.old_apart [CharZero K] [IsAlgClosed K] (l : Origins V y₀)
    (r : Fin 9) (i : Fin 2) (h : z 0 = 0) (p : eval z (residualBase (Y.old r i)) = 0) :
    Apart (Y.old r i) (V.slow.old r i) z := by
  apply (l.old r i).apart (central_ne (V.checks.old r i z h)) p
  change eval z (specialBase (Y.old r i)) = 0 at p
  rw [V.centers.old_base] at p
  exact old_fiber e V.seed V.sextic r h p

end
end EPI.Incidence.Coble.CenterMeet
