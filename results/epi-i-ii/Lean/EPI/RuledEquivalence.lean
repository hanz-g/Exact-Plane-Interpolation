import EPI.ReverseOrder
import EPI.StripSolution

/-! The algebraic identity of solution spaces in §13.4. The equivalence
is over any characteristic-zero field, including for negative u. -/
namespace EPI.Roster.Transform
open EPI.Sextic EPI.Sextic.Sample EPI.Roster.Rect Polynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] [CharZero K] {H Q P t L W : ℕ}
    {a Φ : Contact → K} {U : ℤ}

theorem toSmall_surjective (reg : Regular a) (hp : ∀ e, Φ e ≠ 0)
    (hq : Q+20*H = P+20*t) (hu : U = (↑(2*H) : ℤ)-t)
    (hl : min H (t/2) ≤ L) (W : ℕ) :
    Function.Surjective (toSmall reg hp hq hu L W) := by
  intro s
  obtain ⟨w,hw,hs⟩ := (mem_solutions (A := a) (B := prefactor a Φ U W)
    (D := scale a) (H := H) (L := L) (U := U.toNat) s.val).mp s.property
  obtain ⟨hw₀,hw₁⟩ := (full_iff reg.sep w).mp hw
  rw [show U.toNat = 2*H-t by omega] at hw₀
  obtain ⟨v,hv⟩ := old_exists reg w hw₀ hq
  let r : ruled a Φ H Q t W :=
    ⟨v,old_order reg v w hv,old_compared reg hp v w hv hu hl hw₁⟩
  refine ⟨r,?_⟩
  apply Subtype.ext
  apply recorded_injective a t U.toNat P
  change zMap K (delta a^t) * assemble a U.toNat (toSmall reg hp hq hu L W r).val =
    zMap K (delta a^t) * assemble a U.toNat s.val
  rw [← toSmall_formula reg hp hq hu L r,hs,← hv]

def equivalence (reg : Regular a) (hp : ∀ e, Φ e ≠ 0)
    (hq : Q+20*H = P+20*t) (hu : U = (↑(2*H) : ℤ)-t)
    (hl : min H (t/2) ≤ L) (W : ℕ) :
    ruled a Φ H Q t W ≃ₗ[K] system a Φ H P U L W :=
  LinearEquiv.ofBijective (toSmall reg hp hq hu L W)
    ⟨toSmall_injective reg hp hq hu L W,toSmall_surjective reg hp hq hu hl W⟩

theorem equiv_formula (reg : Regular a) (hp : ∀ e, Φ e ≠ 0)
    (hq : Q+20*H = P+20*t) (hu : U = (↑(2*H) : ℤ)-t)
    (hl : min H (t/2) ≤ L) (v : ruled a Φ H Q t W) :
    backward a v.val =
      zMap K (delta a ^ t) * assemble a U.toNat (equivalence reg hp hq hu hl W v).val :=
  toSmall_formula reg hp hq hu L v

def ruledStrip (a Φ : Contact → K) (d m : ℤ) :=
  ruled a Φ (h d m).toNat (q d m).toNat (Sextic.t d m).toNat (remainder d m).toNat

theorem indices {d m : ℤ} (inS : Strip d m) :
    (q d m).toNat + 20*(h d m).toNat = (p d m).toNat + 20*(Sextic.t d m).toNat ∧
    u d m = (↑(2*(h d m).toNat) : ℤ) - (Sextic.t d m).toNat ∧
    min (h d m).toNat ((Sextic.t d m).toNat/2) = limit d m := by
  have rp := inS.r_pos
  have r₂p := inS.r₂_pos
  have xp := inS.x_nonneg
  have d₀ := inS.1
  have qq := (divisions d m).2.2.2.2.2.1
  have pp := (divisions d m).2.2.2.2.2.2.1
  have h₀ : 0 ≤ h d m := by unfold h s;omega
  have z := parameters d m
  unfold limit
  unfold Sextic.t at *
  omega

def stripEquiv (reg : Regular a) (hp : ∀ e, Φ e ≠ 0) {d m : ℤ} (inS : Strip d m) :
    ruledStrip a Φ d m ≃ₗ[K] stripSystem a Φ d m :=
  equivalence reg hp (indices inS).1 (indices inS).2.1 (indices inS).2.2.le _

end
end EPI.Roster.Transform
