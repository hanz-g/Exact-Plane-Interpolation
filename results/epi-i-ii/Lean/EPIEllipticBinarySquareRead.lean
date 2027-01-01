import EPIEllipticBinaryExactHalf

/-! When h is even and the period avoids both signs, the first h/2 rows form a square interpolation isomorphism. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable {Z : Fin 2 → ℤ → LaurentSeries K}
variable [CharZero K]
variable (p : 0 < n)
variable (L P : (PowerSeries K)ˣ)
variable {S : Type*} [Field S] [Algebra (LaurentSeries K) S]
variable {l : ℕ → ℤ}
open LinearMap Module
open scoped TensorProduct
variable (d : 0 < m) (f : 2*N = n+2*m)

omit [CharZero K] in
theorem rectangle_card (n m : ℕ) :
    Fintype.card (Index n (fun _ => (m:ℤ))) = (n+1)*m := by
  unfold Index
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  simp only [len,Int.toNat_natCast]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]

include d in
theorem even_injective (c : constantCoeff (period (2*m) L P).val ^ 2 ≠ 1) :
    Function.Injective (readJet (fun _ => (m:ℤ))
      (waveLinear (h:=2*m) (by omega) p f L P)) := by
  apply ker_eq_bot.mp
  apply ker_eq_bot'.mpr
  intro x hx
  rw [← LinearMap.mem_ker,mem_readJet] at hx
  apply Subtype.ext
  exact exact_half d p f x.property (wave_hasSum (by omega) p f L P x) c
    (fun i k a => hx i k (by omega))

include d in
theorem square_bijective (c : constantCoeff (period (2*m) L P).val ^ 2 ≠ 1) :
    Function.Bijective (readJet (fun _ => (m:ℤ)) (extendRows S
      (waveLinear (h:=2*m) (by omega) p f L P))) := by
  have u := extend_injective S (even_injective p L P d f c)
  refine ⟨u,range_eq_top.mp (Submodule.eq_top_of_finrank_eq ?_)⟩
  rw [← (LinearEquiv.ofInjective _ u).finrank_eq,finrank_baseChange,
    finrank_pi,rectangle_card]
  have a := (base_dimension (by omega : 0 < 2*(m:ℤ)) f (point L)).2
  rw [show (2*(m:ℤ)).toNat = 2*m by omega,← mul_assoc,mul_comm (n+1) 2,mul_assoc] at a
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) a

end
end EPI.Elliptic.Binary
