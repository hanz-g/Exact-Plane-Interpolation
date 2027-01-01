import EPI.FastSmoothCases

/-! The bridge binary form is the product of the eleven distinct quotient fibers with the scale fixed by the old line. -/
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

def splitForm (x : Point K) : Bin K :=
  C (x 4) * ∏ i : Fin 11, (X 1 - C (parameters x i) * X 0)

theorem split_degree (x : Point K) : (splitForm x).IsHomogeneous 11 := by
  have l := IsHomogeneous.prod univ (fun i : Fin 11 => X 1 - C (parameters x i) * X 0 : Fin 11 → Bin K)
    (fun _ => 1) fun i _ => (isHomogeneous_X K 1).sub ((isHomogeneous_X K 0).C_mul _)
  simpa [splitForm] using l.C_mul (x 4)

theorem split_trace (x : Point K) : Bridge.trace (axis K) (conic K) (splitForm x) = seam x := by
  simp [Bridge.trace,splitForm,seam]

theorem bridge_eq [CharZero K] (e : FieldOfDefinition →+* K) (s : Seed (point e) w₁ r₀) :
    Seam.polynomial r₀ =
      Bridge.change (axis K) (conic K) (MvPolynomial.map C (splitForm (point e))) := by
  apply Bridge.unique s.bridge.generated ⟨_,split_degree _,rfl⟩
  rw [s.bridge.2.2,Bridge.trace_formula,split_trace,Bridge.central (opens e) (point_solves e)]

theorem fiber_map (D : Fin (m+1) → H n K) (u : Fin n → K) :
    fiberAt u D = MvPolynomial.map (eval u) (Seam.polynomial D) :=
  (polynomial_map (eval u) D).symm

theorem split_change [CharZero K] (e : FieldOfDefinition →+* K) (s : Seed (point e) w₁ r₀)
    (z : Fin 2 → K) : fiberAt z r₀ =
      Bridge.change (eval z (axis K)) (eval z (conic K)) (splitForm (point e)) := by
  rw [fiber_map,bridge_eq e s,Bridge.change_map,MvPolynomial.map_map]
  have g : (eval z).comp C = RingHom.id K := by ext;simp
  rw [g,MvPolynomial.map_id]

end
end EPI.Incidence.Coble.FastSmooth
