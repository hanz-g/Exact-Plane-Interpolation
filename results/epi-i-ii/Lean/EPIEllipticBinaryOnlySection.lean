import EPIEllipticBinaryMarkedSection

/-! Every admissible holomorphic coefficient sequence is a unique scalar multiple of the marked one. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
local notation "L₀" => LaurentSeries K
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable {Z : Fin 2 → ℤ → LaurentSeries K}


theorem SectionRule.unique (a : SectionRule t Z) :
    ∃! r : L₀, Z = r • seed K t := by
  let r := -Z 1 0
  have h := seed_shift (K:=K) t
  have all (d : ℤ) : ∀ i, Z i d = r * seed K t i d := by
    induction d using Int.induction_on with
    | zero =>
      intro i
      fin_cases i
      · have e : ¬Even ((0:ℤ)+1-(0:Fin 2).val) := by decide
        change Z 0 0 = r * seed K t 0 0
        rw [a.parity 0 0 e,h.parity 0 0 e,mul_zero]
      change Z 1 0 = r * seed K t 1 0
      rw [seed_initial]
      simp [r]
    | succ j ih =>
      intro i
      have y := a.shift i.rev j
      have z := h.shift i.rev j
      rw [Fin.rev_rev] at y z
      rw [y,z,ih,mul_left_comm]
    | pred j ih =>
      intro i
      let b := -(j:ℤ)-1
      have y := a.shift i b
      have z := h.shift i b
      dsimp only [b] at y z
      rw [sub_add_cancel] at y z
      apply mul_left_cancel₀ (show -((parameter K).val ^ ((t:ℤ)*(2*b+1))) ≠ 0 by
        exact neg_ne_zero.mpr (zpow_ne_zero _ (parameter K).ne_zero))
      dsimp only [b]
      rw [← y,mul_left_comm,← z,ih]
  refine ⟨r,funext fun i => funext fun d => all d i,?_⟩
  intro a e
  have y : Z 1 0 = a * seed K t 1 0 := congrFun (congrFun e 1) 0
  simp [r,y,seed_initial]

end
end EPI.Elliptic.Binary
