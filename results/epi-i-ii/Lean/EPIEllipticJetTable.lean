import EPIEllipticTateMatrix

/-! Cut the scaled Fourier table at an arbitrary jet profile. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

variable {n d e j : ℕ} {h N v u : ℤ} {l : ℕ → ℤ}

open scoped Classical
variable {K : Type*} [Field K] {t : ℕ} {k : ℕ}

open PowerSeries
variable {L : (PowerSeries K)ˣ} {ξ : PowerSeries K}

open Module LinearMap
variable {S : Type*} [Field S] {a x : ℤ} {z : ℝ} {r : ℕ → ℤ}

def includeJet (w : ∀ i ≤ n, r i ≤ l i) : Index n r → Index n l :=
  fun y => ⟨y.1,Fin.castLE (Int.toNat_le_toNat (w _ (Nat.le_of_lt_succ y.1.isLt))) y.2⟩

theorem include_injective (w : ∀ i ≤ n, r i ≤ l i) :
    Function.Injective (includeJet w) := by
  rintro ⟨i,k⟩ ⟨j,t⟩ e
  have a : i = j := (Sigma.mk.inj e).1
  subst j
  have y : k.val = t.val := congrArg (fun z : Index n l => z.2.val) e
  rw [Fin.ext y]

def table (n : ℕ) (h N : ℤ) (l r : ℕ → ℤ)
    (L : (PowerSeries K)ˣ) (ξ : PowerSeries K) (f : PowerSeries K →+* S) :
    (Index n l → S) →ₗ[S] (Index n r → S) :=
  Matrix.mulVecLin (fun t c =>
    f (series n h N l (freq N l c.1 c.2) c.1 t.1 t.2.val L ξ))

variable {f : PowerSeries K →+* S}

theorem table_bijective (z : IsUnit (full n h N l L ξ).det) (f : PowerSeries K →+* S) :
    Function.Bijective (table n h N l l L ξ f) := by
  have g := z.map f
  rw [RingHom.map_det,← Matrix.isUnit_iff_isUnit_det] at g
  have u : Function.Injective (table n h N l l L ξ f) :=
    Matrix.mulVec_injective_of_isUnit g
  exact ⟨u,LinearMap.surjective_of_injective u⟩

theorem table_drop (z : IsUnit (full n h N l L ξ).det)
    (w : ∀ i ≤ n, l i ≤ r i) (f : PowerSeries K →+* S) :
    Function.Injective (table n h N l r L ξ f) := by
  intro x y e
  apply (table_bijective z f).1
  funext t
  exact congrFun e (includeJet w t)

theorem table_add (z : IsUnit (full n h N l L ξ).det)
    (w : ∀ i ≤ n, r i ≤ l i) (f : PowerSeries K →+* S) :
    Function.Surjective (table n h N l r L ξ f) := by
  intro x
  obtain ⟨y,rfl⟩ := (include_injective w).surjective_comp_right x
  obtain ⟨a,rfl⟩ := (table_bijective z f).2 y
  exact ⟨a,rfl⟩

end
end EPI.Elliptic
