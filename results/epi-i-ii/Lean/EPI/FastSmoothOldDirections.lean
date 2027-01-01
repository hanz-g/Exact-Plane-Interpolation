import EPI.FastSmoothRays
import EPI.FastSmoothTwo

/-! At each old mark, every tangent direction of the sextic is one of the two projected normalization velocities. -/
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
variable {a₀ : Fin 9} {b₀ : Bool} {Y₁ : Bool → Fin 2 → Bin K}
open FastCurve
variable {α : Pairs}

theorem site_factors (e : FieldOfDefinition →+* K) (a : Fin 9) (b : Bool) :
    ∃ Y, Factors (point e) (site (point e) (indexOf a)) (Cusp.linear (point e) (a,b)) Y := by
  have r := origin_divides e (indexOf a) b
  rw [ordered_index] at r
  choose Y h using r
  exact ⟨Y,h⟩

theorem old_directions [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K)
    (l : Equation (point e) F) (a : Fin 9) (n : z ≠ 0)
    (h : eval z (top 2 (shift (site (point e) (indexOf a)) (affine F))) = 0) :
    ∃ (b : Bool) (Y : Fin 2 → Bin K) (s : K), s ≠ 0 ∧
      Factors (point e) (site (point e) (indexOf a)) (Cusp.linear (point e) (a,b)) Y ∧
      branchRay Y (Cusp.spot (point e) (a,b)) = s • z := by
  choose y v using site_factors e a
  have g : ExactOrder (site (point e) (indexOf a)) (affine F) 2 :=
    (affine_sextic e l).1.order _
  have k (b : Bool) := (v b).tangent l g.1 (Cusp.prime (point e) (a,b)).ne_zero
    (vanish_self (Cusp.spot (point e) (a,b))) (chart_at e (a,b))
  rcases two_directions (homogeneousComponent_isHomogeneous _ _) g.initial (k false)
    (k true) (independent_rays e a v) n h with ⟨s,t,q⟩|⟨s,t,q⟩
  · exact ⟨false,_,s,t,v false,q⟩
  exact ⟨true,_,s,t,v true,q⟩

theorem axis_spot (o : Marked.Open x₀) (a : Pairs) :
    eval (Cusp.spot x₀ a) (axis K) ≠ 0 := by
  rw [axis,map_mul,eval_X,eval_X]
  exact mul_ne_zero (o.nonzero (Image.label _)) one_ne_zero

end
end EPI.Incidence.Coble.FastSmooth
