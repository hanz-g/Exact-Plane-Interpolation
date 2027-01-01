import EPI.SeamCenterMeetCommon

/-! At the first marked point the common special fiber is precisely the line direction on the old component. This point is off the seam. -/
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

theorem first_line (V : Cover Y s) (i : Fin 2) :
    residualRows (Y.first i) 0 = ray i (X 1) 0 := by
  change specialLayers (Y.first i) 0 = _
  rw [V.centers.first_layers,recentered,first_lead V.center.jets V.center.line]

theorem first_radial (V : Cover Y s) (i : Fin 2) :
    residualRows (V.slow.first i) 0 = X 0 := (V.slow.first_eq i).leading

theorem first_off [CharZero K] [IsAlgClosed K] (V : Cover Y s) :
    eval 0 (residualBase (Y.first 1)) ≠ 0 := by
  change eval 0 (specialBase (Y.first 1)) ≠ 0
  rw [V.centers.first_base]
  exact MarkedMeet.unit_at_line (Seam.node e V.sextic)

theorem first_old [CharZero K] [IsAlgClosed K] (V : Cover Y s) (h : z 0 = 0)
    (c : Common (Y.first i₀) (V.slow.first i₀) z a₀ b₀) : b₀ = 0 := by
  by_contra k
  have a := (mul_eq_zero.mp c.2.1).resolve_right k
  have n : eval z (SlowContacts.central (V.slow.first i₀)) = 0 := by
    rw [SlowContacts.central,(V.slow.first_eq i₀).base]
    exact a
  have w : eval z (SlowContacts.layers (V.slow.first i₀) 0) = 0 := by
    rw [SlowContacts.layers,Function.comp_apply,(V.slow.first_eq i₀).leading,eval_X,h]
  have d := V.slow.coefficient (i:=i₀) (z:=z) ⟨n,w⟩
  have p := c.2.2.2
  change atPair a₀ b₀ (fiberAt z (SlowContacts.layers (V.slow.first i₀))) = 0 at p
  rw [SlowContacts.degree_one,w,zero_mul,zero_add] at p
  exact mul_ne_zero d k p

theorem first_iff [CharZero K] [IsAlgClosed K] (V : Cover Y s) (h : z 0 = 0) :
    Common (Y.first i₀) (V.slow.first i₀) z a₀ b₀ ↔
      i₀ = 1 ∧ z = 0 ∧ a₀ ≠ 0 ∧ b₀ = 0 := by
  constructor
  · intro p
    have b := first_old V h p
    subst b₀
    have n := p.1.resolve_right (not_not.mpr rfl)
    have k := (hit_axis n).mp p.2.2.1
    rw [first_line V,(ray_diff _ _ _ 0).1] at k
    fin_cases i₀
    · exact (one_ne_zero ((ray_eq 0 (z 1)).symm.trans k)).elim
    have u : z 1 = 0 := k
    exact ⟨rfl,by funext j;fin_cases j <;> simp [h,u],n,rfl⟩
  rintro ⟨rfl,rfl,n,rfl⟩
  refine ⟨.inl n,mul_zero _,(hit_axis n).mpr ?_,(hit_axis n).mpr ?_⟩
  · rw [first_line V,(ray_diff _ _ _ 0).1]
    rfl
  rw [first_radial V,eval_X]
  rfl

end
end EPI.Incidence.Coble.CenterMeet
