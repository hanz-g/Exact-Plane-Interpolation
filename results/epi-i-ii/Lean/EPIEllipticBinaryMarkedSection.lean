import EPIEllipticBinaryCriterion

/-! In the primitive frame, q^(1/4) times the distinguished section has the opposite parities, with one minus sign. -/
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


def seed (K : Type*) [Field K] (t : ℕ) (i : Fin 2) (d : ℤ) : LaurentSeries K :=
  if i = 0 then includePS K (atom K t 1 d) else -includePS K (atom K t 0 d)

structure SectionRule (t : ℕ) (Z : Fin 2 → ℤ → LaurentSeries K) : Prop where
  parity : ∀ (i : Fin 2) (d : ℤ), ¬Even (d+1-i.val) → Z i d = 0
  shift : ∀ (i : Fin 2) (d : ℤ), Z i.rev (d+1) = -((parameter K).val ^ ((t:ℤ)*(2*d+1))) * Z i d

theorem seed_shift (t : ℕ) : SectionRule t (seed K t) := by
  constructor
  · intro i d l
    fin_cases i
    · have e : ¬ Even (d-1) := by rw [Int.even_iff] at l ⊢;dsimp only at l;omega
      exact (congrArg (includePS K) (atom_parity t 1 d e)).trans (map_zero _)
    change -includePS K (atom K t 0 d) = 0
    rw [atom_parity t 0 d (by rw [Int.even_iff] at l ⊢;dsimp only at l;omega),
      map_zero,neg_zero]
  intro i d
  fin_cases i
  · change -includePS K (atom K t 0 (d+1)) = -_ * includePS K (atom K t 1 d)
    have a := exchange (K:=K) t 1 d
    rw [sub_self,Nat.cast_one] at a
    rw [a,neg_mul]
  change includePS K (atom K t 1 (d+1)) = -_ * -includePS K (atom K t 0 d)
  have a := exchange (K:=K) t 0 d
  rw [sub_zero,Nat.cast_one] at a
  rw [neg_mul_neg,a]

theorem seed_initial (t : ℕ) : seed K t 1 0 = -1 := by simp [seed,atom]

end
end EPI.Elliptic.Binary
