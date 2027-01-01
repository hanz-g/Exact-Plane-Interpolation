import EPI.FastSmoothFirstInputs

/-! The translated stack on the normalization is an explicit linear transform of the quotient polynomial with a common factor of order 23. -/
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
variable {f₀ : R K} {s t₀ : Rat K} {W₀ : Levels → R K}

def transformed (x : Point K) (f Q a b : Bin K) :=
  atPair (axis K*a + jetTrace x 6 1 f*b) (conic K*a+Q*b)
    (MvPolynomial.map C (splitForm x))

theorem transformed_eval (x : Point K) (f Q a b : Bin K) (z : Fin 2 → K) :
    eval z (transformed x f Q a b) =
      atPair (eval z (axis K) * eval z a + eval z (jetTrace x 6 1 f) * eval z b)
        (eval z (conic K) * eval z a + eval z Q * eval z b) (splitForm x) := by
  have g : (eval z).comp C = RingHom.id K := by ext;simp
  rw [transformed,map_pair,MvPolynomial.map_map,g,MvPolynomial.map_id]
  simp only [map_add,map_mul]

theorem transformed_fraction [CharZero K] (e : FieldOfDefinition →+* K)
    (u : Seed (point e) w₁ r₀) (l : Aligned (point e) f₀)
    (v : Seam.discrepancy (point e) f₀ = axis K * Q₀) (a b : Bin K) :
    let x := point e
    atPair (inc (axis K)^2 * inc a) (inc (Image.V x 0)^6 * inc b)
      (Seam.polynomial (profile x f₀ r₀)) =
        common x * (inc (axis K)^2)^11 * inc (transformed x f₀ Q₀ a b) := by
  dsimp only
  rw [profile_eq _ (bridge_eq e u),map_mul,pair_const,pair_plug,first_column l,
    second_column l v,Bridge.pair_scale ((split_degree _).map (Seam.scalar K)),← mul_assoc,
    transformed,map_pair,MvPolynomial.map_map]
  simp only [map_add,map_mul,Seam.scalar]

end
end EPI.Incidence.Coble.FastSmooth
