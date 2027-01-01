import EPI.SeamParameterLift

/-! The graph criterion in terms of algebra maps to the ground field. -/
namespace EPI.Incidence.Coble.ParameterOpen
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open MvPolynomial Image EPI.Incidence.Coble.SplitSections
open EPI.Incidence.Coble.NormalBase EPI.Incidence.Coble.PlaneBlowup
variable {K A B : Type*} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
variable {z w : Fin 2 → K} {a : K}
variable {G : Piece K} {ρ : H 2 K →ₐ[K] A} {σ : Polynomial K →ₐ[K] A}

def Graph (G : Piece K) : Prop := ∀ (z : Fin 2 → K) (a : K), eval z G.t ≠ 0 →
    ((eval z G.eqn = 0 ∧ eval z G.d ≠ 0 ∧ eval z G.d * a = eval z G.b) ↔
      (G.den.eval a ≠ 0 ∧ ∀ i, (G.num i).eval a = G.den.eval a * z i))

def Left (G : Piece K) (ρ : H 2 K →ₐ[K] A) (x : A) :=
  ρ G.eqn = 0 ∧ IsUnit (ρ G.d) ∧ ρ G.d * x = ρ G.b

def Right (G : Piece K) (ρ : H 2 K →ₐ[K] A) (σ : Polynomial K →ₐ[K] A) :=
  IsUnit (σ G.den) ∧ ∀ i, σ (G.num i) = σ G.den * ρ (X i)

theorem field_criterion (g : Graph G)
    {p : H 2 K →ₐ[K] K} {q : Polynomial K →ₐ[K] K} (t : IsUnit (p G.t)) :
    Left G p (q Polynomial.X) ↔ Right G p q := by
  let z : Fin 2 → K := fun i => p (X i)
  let a := q Polynomial.X
  have f : p = aeval z := MvPolynomial.algHom_ext (fun i => (aeval_X z i).symm)
  have k : q = Polynomial.aeval a := Polynomial.algHom_ext (Polynomial.aeval_X a).symm
  have r (F : H 2 K) : p F = eval z F := by rw [f,aeval_eq_eval]
  have u (F : Polynomial K) : q F = F.eval a := by rw [k];rfl
  have m := g z a ((r _ ▸ t : IsUnit (eval z G.t)).ne_zero)
  unfold Left Right
  simp only [isUnit_iff_ne_zero,← r,← u] at m ⊢
  exact m

theorem reflect (g : Graph G) (t : IsUnit (ρ G.t)) (τ : A →ₐ[K] K) :
    (τ (ρ G.eqn) = 0 ∧ IsUnit (τ (ρ G.d)) ∧
      τ (ρ G.d * σ Polynomial.X) = τ (ρ G.b)) ↔
    (IsUnit (τ (σ G.den)) ∧ ∀ i, τ (σ (G.num i)) = τ (σ G.den * ρ (X i))) := by
  simp only [map_mul]
  exact field_criterion g (p:=τ.comp ρ) (q:=τ.comp σ) (t.map τ)
end
end EPI.Incidence.Coble.ParameterOpen
