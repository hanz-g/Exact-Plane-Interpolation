import EPI.MarkedMeetCenter

/-! The boundary relation of the slow pencil forces its limiting tangent away from the fast line. Only the residue of the original sample is needed. -/
namespace EPI.Incidence.Coble.MarkedMeet
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup
open EPI.Incidence.Coble.FastSmooth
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
variable {m : ℕ} {w₀ : Fin 2 → K} {Z₀ : Fin 2 → L}
variable {ζ ξ : Fin 2 → PowerSeries K} {Q : MvPolynomial (Fin n) (PowerSeries K)}
variable {y₁ y₂ : Fin n → PowerSeries K}
open EPI.Incidence.Implicit

variable {Q₁ Q₂ : MvPolynomial (Fin 2) (PowerSeries K)}
variable {q₁ q₂ : R (Geometric K)}
variable {x₀ : Point K} {i : Fin 2} {v₀ : Ten → L × L}

def slopeTest {S : Type*} [CommRing S] (x : Point S) :=
  pairs x ^ 2 * x 4 - 2 * x 0 ^ 5 * 16

theorem slope_map (f : A →+* B) (x : Point A) :
    f (slopeTest x) = slopeTest (f ∘ x) := by
  simp only [slopeTest,pairs,contact,map_mul,map_sub,map_pow,map_prod,map_ofNat,Function.comp_apply]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 2400000 in
theorem slope_residue : slopeTest start = 8 := by
  simp only [slopeTest,pairs,Fin.prod_univ_succ]
  decide +kernel

theorem slope_ne (e : FieldOfDefinition →+* K) : slopeTest (point e) ≠ 0 := by
  rw [point,← slope_map]
  apply (map_ne_zero_iff e e.injective).mpr
  apply (map_ne_zero_iff loc loc.injective).mp
  rw [slope_map,loc_model,localPoint,← slope_map]
  have h : IsUnit (slopeTest solution) := by
    rw [Marked.unit_iff,slope_map,Marked.residue,slope_residue]
    decide +kernel
  exact (h.map realize).ne_zero

theorem away_line (h : Balanced (point e) q) (l : q.IsHomogeneous 1) :
    eval ![0,1] q ≠ 0 := by
  obtain ⟨u,v,rfl⟩ := linear_split l
  obtain ⟨a,b⟩ := h
  simp [atStart,atEnd,Cusp.coord,smul_eq_C_mul] at a b ⊢
  intro z
  subst v
  apply mul_ne_zero (slope_ne e) (show u ≠ 0 from fun k => a (by simp [k]))
  unfold slopeTest
  linear_combination -b

end
end EPI.Incidence.Coble.MarkedMeet
