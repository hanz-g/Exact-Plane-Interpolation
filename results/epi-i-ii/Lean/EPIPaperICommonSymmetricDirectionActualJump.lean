import EPIPaperICommonSymmetricDirectionExactLength
import EPIPaperICommonSymmetricDirectionThreeP
import EPIPaperIFastThreeDrop

/-! The common quotient index for the two tests is a minus three, before truncation to either symmetric degree -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
universe u v
open Polynomial
variable {A : Type u} [CommRing A] {J : Ideal A} {u₀ : ℕ → ℕ}
variable {k m d : ℕ} {p : A[X]}

open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
variable {V : ModuleCat.{u} A}

open EPI.Elliptic EPI.Mixed
open EPI.Incidence.Coble.SmoothingWithArcs
variable {D : EPI.Incidence.Coble.Div} {P : Powers} {z : ℚ}


theorem actual_jump (t : FastData D P z) :
    let u₀ := order z.den z.num.toNat P.a.toNat P.b.toNat
    u₀ (P.a.toNat-3+1) = u₀ (P.a.toNat-3) + 3 := by
  have ha := fast_power t
  have w : 2.37 ≤ (P.b:ℝ)/P.a := t.window.1
  have hp : (0:ℝ) < P.a := by exact_mod_cast (show 0 < P.a by omega)
  have hb : 7 ≤ P.b := by
    have := (le_div_iff₀ hp).mp w
    have : (8:ℝ) ≤ P.a := by exact_mod_cast ha
    exact_mod_cast (by linarith : (7:ℝ) ≤ P.b)
  obtain ⟨r,s⟩ := drop_row t 0 (by decide)
  have h₀ := fast_order (n:=P.a.toNat) (o:=0) t.contact rfl (j:=2) (by omega)
  have h₁ := fast_order (n:=P.a.toNat) (o:=0) t.contact rfl (j:=3) (by omega)
  simp only [Nat.sub_zero] at r s
  dsimp only
  rw [show P.a.toNat-3+1 = P.a.toNat-2 by omega,← h₀,← h₁,r,s]
  omega

theorem actual_flag_iff (K : Type u) [Field K] [CharZero K] [Algebra K A]
    (t : FastData D P z) {x : A} (reg : IsLeftRegular x)
    (b c : Module.Basis Bool A V) {o : ℕ} (ho : o ≤ 1) :
    carries b c (Ideal.span {x}) (order z.den z.num.toNat P.a.toNat P.b.toNat)
      (P.a.toNat-o) ↔ c.repr (b false) true ∈ Ideal.span {x} ^ 3 := by
  have ha := fast_power t
  have unit : IsUnit (((2-o+1:ℕ)):A) := by
    have v : IsUnit ((2-o+1:ℕ):K) := isUnit_iff_ne_zero.mpr (by exact_mod_cast (Nat.succ_ne_zero (2-o)))
    simpa only [map_natCast] using v.map (algebraMap K A)
  exact carries_iff_depth (mono_order _ _ _ _) reg (by omega) unit
    (order_step (contact_three t.contact).le _ _) (actual_jump t)

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
