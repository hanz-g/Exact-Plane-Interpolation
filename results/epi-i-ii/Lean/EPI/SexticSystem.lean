import EPI.SexticSolution

/-! Keep the signed exponent u in (13.3). The nonnegative truncation
is taken only for the graph multiplicities, as required by (13.2). -/
namespace EPI.Roster.Rect
open EPI.Sextic.Sample Polynomial Matrix Module LinearMap
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {H Q L W : ℕ} {U : ℤ} {A Φ : Contact → K}

def prefactor (A Φ : Contact → K) (U : ℤ) (W : ℕ) (e : Contact) : K :=
  (den A e ^ U * Φ e ^ W)⁻¹

def system (A Φ : Contact → K) (H Q : ℕ) (U : ℤ) (L W : ℕ) :=
  solutions A (prefactor A Φ U W) (scale A) H Q U.toNat L

def satisfies (A Φ : Contact → K) (H : ℕ) (U : ℤ) (L W : ℕ) (w : Pieces K Q) :=
  Solves A (prefactor A Φ U W) (scale A) H U.toNat L W w

theorem system_iff (sep : Function.Injective (fun e => -A e))
    (p : (H : ℤ) + 2*Q = 20*U+6*W) (w : Pieces K Q) :
    w ∈ system A Φ H Q U L W ↔ satisfies A Φ H U L W w := by
  apply (solves_iff sep _ w).symm
  omega

theorem prefactor_zero (A Φ : Contact → K) (u : ℕ) :
    prefactor A Φ u 0 = reciprocal A u := by
  funext e
  rw [prefactor,zpow_natCast,pow_zero,mul_one,reciprocal]

theorem system_zero (A Φ : Contact → K) (H Q u L : ℕ) :
    system A Φ H Q u L 0 = solutions A (reciprocal A u) (scale A) H Q u L := by
  rw [system,prefactor_zero,Int.toNat_natCast]

theorem eval_comparison (A Φ : Contact → K) (H : ℕ) (U : ℤ) (W : ℕ)
    (w : Pieces K Q) (h : ∀ j, ((assemble A U.toNat w).coeff j).natDegree ≤ H)
    (e : Contact) (T : K) (ht : 1 + scale A e*T ≠ 0) :
    let a := A e
    let c := scale A e
    let f := assemble A U.toNat w
    (J A (prefactor A Φ U W) (scale A) (read H Q f) e).eval T =
      (1+c*T)^H / (den A e ^ U * Φ e ^ W) *
        eval₂ (evalRingHom (a*(1-c*T)/(1+c*T))) (a^2) f := by
  dsimp only
  rw [J_eval _ _ _ _ _ _ ht,encode_read ⟨assemble_degree A U.toNat w,h⟩,prefactor,
    div_eq_mul_inv,div_eq_mul_inv]

theorem system_finite (sep : Function.Injective (fun e => -A e)) :
    FiniteDimensional K (system A Φ H Q U L W) :=
  solution_finite sep

end
end EPI.Roster.Rect
