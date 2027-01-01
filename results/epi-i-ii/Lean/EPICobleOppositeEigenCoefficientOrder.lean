import EPICobleFractionalOrderTransfer

/-! The local opposite-side coefficients transform by the actual
powers of the determinant factor and the two eigenvalues. Expressing
these factors by the same uniformizer and units gives the exact
integrality and vanishing-order exchange even for fractional inputs. -/
noncomputable section
namespace EPI.CobleFractionalOrderTransfer
set_option autoImplicit false
universe u v

private theorem map_unit_zpow {R : Type u} [CommRing R] {F : Type v} [Field F]
    (φ : R →+* F) (ε : Rˣ) (n : ℤ) :
    φ ((ε^n : Rˣ) : R) = (φ (ε : R))^n := by
  let f := Units.map φ.toMonoidHom
  have h : (↑(f (ε^n)) : F) = (↑((f ε)^n : Fˣ) : F) :=
    congrArg (fun v : Fˣ => (v : F)) (map_zpow f ε n)
  change (↑(f (ε^n)) : F) = (↑(f ε) : F)^n
  exact h.trans (Units.val_zpow_eq_zpow_val (f ε) n)

theorem fractionalAtLeast_iff_of_eigen_coefficient
    {R : Type u} [CommRing R] {F : Type v} [Field F] (φ : R →+* F)
    (ζ P₂ Pplus Pminus : R) (hζ : φ ζ ≠ 0) (η₂ ηplus ηminus : Rˣ)
    (h₂ : P₂ = ζ*(η₂ : R)) (hplus : Pplus = ζ*(ηplus : R))
    (hminus : Pminus = (ηminus : R))
    (m r : ℕ) (u₀ : ℤ) (b d : F)
    (h : b = (φ P₂)^(-u₀) * (φ Pminus)^m * (φ Pplus)^r * d) :
    FractionalAtLeast φ ζ ((r : ℤ)-u₀).toNat b ↔
      FractionalAtLeast φ ζ (u₀-(r : ℤ)).toNat d := by
  let x := φ ζ
  let ε := η₂^(-u₀)*ηminus^m*ηplus^r
  have hε : φ (ε : R) = (φ (η₂ : R))^(-u₀)*(φ (ηminus : R))^m*(φ (ηplus : R))^r := by
    unfold ε
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, map_unit_zpow]
  have hX : x^(-u₀)*x^r = x^((r : ℤ)-u₀) := by
    rw [← zpow_natCast x r, ← zpow_add₀ hζ]
    exact congrArg (fun q : ℤ => x^q) (by omega)
  have hB : b = x^((r : ℤ)-u₀) * φ (ε : R) * d := by
    calc
      b = (φ P₂)^(-u₀) * (φ Pminus)^m * (φ Pplus)^r * d := h
      _ = (x^(-u₀)*(φ (η₂ : R))^(-u₀)) * (φ (ηminus : R))^m *
          (x^r*(φ (ηplus : R))^r) * d := by
        rw [h₂,hplus,hminus,map_mul,map_mul,mul_zpow,mul_pow]
      _ = (x^(-u₀)*x^r) * ((φ (η₂ : R))^(-u₀)*(φ (ηminus : R))^m*(φ (ηplus : R))^r) * d := by
        ring
      _ = _ := by rw [hX,hε]
  have hN : -((r : ℤ)-u₀) = u₀-(r : ℤ) := by omega
  simpa only [hN] using fractionalAtLeast_iff_of_exact_signed_shift φ ζ hζ ε ((r : ℤ)-u₀) b d hB

end EPI.CobleFractionalOrderTransfer
