import EPIPaperICommonCoarseIntegralInAllDegrees

/-! I, §7.5. Permuted integral characters, with their Laurent change on every actual column. -/

namespace EPI.FastChain.Coarse
noncomputable section
set_option autoImplicit false
universe u
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
open TauCeti.SymmetricAlgebra (homogeneousSubmoduleMapₛₗ)
variable {R S V W : Type u} [CommRing R] [CommRing S] {d : ℕ}

section
/-! I, §7.5. The ordered transition, including all local units, is injective in every degree. -/
open Pole
variable {K : Type u} [Field K] {p : Two (LaurentSeries K)}
variable {w : Fin (d+1) → LaurentSeries K} {l : Fin (d+1) → ℤ}
    {δ : Equiv.Perm (Fin (d+1))}

/-- Divide by the actual transition factors of the far frame, make
the binary change of variables, then read the specified regular
generators. The permutation is independent at the two ends. -/
def transitionMap (p : Two (LaurentSeries K)) (w : Fin (d+1) → LaurentSeries K)
    (l : Fin (d+1) → ℤ) (δ : Equiv.Perm (Fin (d+1))) :
    (Fin (d+1) → LaurentSeries K) →ₗ[LaurentSeries K] (Fin (d+1) → LaurentSeries K) where
  toFun x j := param K ^ l (δ.symm j) * act p d (fun i => x i / w i) (δ.symm j)
  map_add' x y := by
    have e : (fun i => (x+y) i / w i) = (fun i => x i / w i) + (fun i => y i / w i) :=
      funext fun _ => add_div _ _ _
    funext j
    rw [e,map_add,Pi.add_apply,mul_add]
    rfl
  map_smul' a x := by
    have e : (fun i => (a • x) i / w i) = a • (fun i => x i / w i) :=
      funext fun i => mul_div_assoc a (x i) (w i)
    funext j
    rw [e,map_smul,Pi.smul_apply,smul_eq_mul,mul_left_comm]
    rfl

theorem transition_apply (x : Fin (d+1) → LaurentSeries K) (j : Fin (d+1)) :
    transitionMap p w l δ x (δ j) = param K ^ l j * act p d (fun i => x i / w i) j := by
  simp [transitionMap]

theorem transition_injective (a : Function.Injective (act p d)) (u : ∀ i, w i ≠ 0) :
    Function.Injective (transitionMap p w l δ) := by
  intro x y e
  have v : (fun i => x i / w i) = fun i => y i / w i := a (by
    funext i
    have t := congrFun e (δ i)
    rw [transition_apply,transition_apply] at t
    exact mul_left_cancel₀ (zpow_ne_zero _ (variable_ne_zero (K:=K))) t)
  funext i
  have e := congrFun v i
  simp only [div_eq_mul_inv] at e
  exact mul_right_cancel₀ (inv_ne_zero (u i)) e
end

section
/-! I, §7.5. Dividing a column by its actual transition factor kills its character. -/
open Pole
variable {K : Type u} [Field K] {p : Two (LaurentSeries K)}
variable {w : Fin (d+1) → LaurentSeries K} {l : Fin (d+1) → ℤ}
    {δ : Equiv.Perm (Fin (d+1))}
open EPI.Incidence.Coble.TwistedNode Descent
attribute [local instance] weightModule
variable {m : ℕ} {ξ : K} (h : IsPrimitiveRoot ξ m) (hm : m ≠ 0)
   {c t : Fin (d+1) → ℤ} {b : Fin 2}

theorem fixed_quotient (b : Fin 2) (y : (columnNode h hm c).LocalSections)
    (g : ∀ i, rotate (cycle_ne h hm b) (w i) = lc K (ξ ^ residue m (c i)) * w i) (i : Fin (d+1)) :
    rotate (cycle_ne h hm b) (axes (columnNode h hm c) b y i / w i) =
      axes (columnNode h hm c) b y i / w i := by
  have n := h.ne_zero hm
  have e : lc K (ξ ^ residue m (c i)) ≠ 0 :=
    (map_ne_zero (lc K)).mpr (pow_ne_zero _ n)
  have v : rotate (cycle_ne h hm b) (axes (columnNode h hm c) b y i) =
      lc K (ξ ^ residue m (c i)) * axes (columnNode h hm c) b y i :=
    (axes_integral (columnNode h hm c) b y i).2
  rw [map_div₀,v,g,mul_div_mul_left _ _ e]

theorem transition_character (b : Fin 2)
    (y : (columnNode h hm c).LocalSections)
    (g : ∀ i, rotate (cycle_ne h hm b) (w i) = lc K (ξ ^ residue m (c i)) * w i)
    (f : ∀ i j, rotate (cycle_ne h hm b) (p (std _ i) j) = p (std _ i) j)
    (j : Fin (d+1)) :
    rotate (cycle_ne h hm b) (transitionMap p w l δ (axes (columnNode h hm c) b y) (δ j)) =
      lc K (cyclicScalars ξ b ^ l j) * transitionMap p w l δ (axes (columnNode h hm c) b y) (δ j) := by
  have e := act_fixed _ (p:=p) f (fixed_quotient h hm b y g)
  rw [transition_apply,map_mul,rotate_power h hm b,e,mul_assoc]
end

section
/-! I, §7.5. Four integral entries at degree one suffice in all degrees, with the correct weight after permutation. -/
open Pole
variable {K : Type u} [Field K] {p : Two (LaurentSeries K)}
variable {w : Fin (d+1) → LaurentSeries K} {l : Fin (d+1) → ℤ}
    {δ : Equiv.Perm (Fin (d+1))}
open EPI.Incidence.Coble.TwistedNode Descent
attribute [local instance] weightModule
variable {m : ℕ} {ξ : K} (h : IsPrimitiveRoot ξ m) (hm : m ≠ 0)
   {c t : Fin (d+1) → ℤ} {b : Fin 2}

/-- Only four entries of a rank-two matrix have to be checked for
integrality. The conclusion holds at once for every column. -/
theorem transition_value (b : Fin 2) {a a' u v z : ℤ}
    (q : IntegralPair (normalized p a a' u v))
    (o : ∀ i, HasOrder (w i) (columnWeight u v z d i))
    (g : ∀ i, rotate (cycle_ne h hm b) (w i) = lc K (ξ ^ residue m (c i)) * w i)
    (f : ∀ i j, rotate (cycle_ne h hm b) (p (std _ i) j) = p (std _ i) j)
    (r : ∀ j, l j = columnWeight a a' z d j)
    (e : ∀ j, cyclicScalars ξ b ^ l j = ξ ^ residue m (t (δ j)))
    (y : (columnNode h hm c).LocalSections) (j : Fin (d+1)) :
    AxisValue h hm (residue m (t j)) b
      (transitionMap p w l δ (axes (columnNode h hm c) b y) j) := by
  obtain ⟨j,rfl⟩ := δ.surjective j
  constructor
  · rw [transition_apply,r]
    exact normalized_integral q o (fun i => (axes_integral (columnNode h hm c) b y i).1) j
  rw [← e]
  exact transition_character h hm b y g f j
end

section
/-! I, §7.5. Read an ordinary basis element with its actual clearing denominator in the changed axes. -/
open Pole
variable {K : Type u} [Field K] {p : Two (LaurentSeries K)}
variable {w : Fin (d+1) → LaurentSeries K} {l : Fin (d+1) → ℤ}
    {δ : Equiv.Perm (Fin (d+1))}

theorem transition_vector (hw : ∀ i, w i ≠ 0)
    {x f : Fin (d+1) → LaurentSeries K} (q : LaurentSeries K)
    (a : ∀ i, x i = q * (w i * f i)) (r : Fin (d+1))
    (e : act p d f = Pi.single r 1) (j : Fin (d+1)) :
    transitionMap p w l δ x (δ j) = q * (if r = j then param K ^ l j else 0) := by
  have h : (fun i => x i / w i) = q • f := by
    funext i
    apply (div_eq_iff (hw i)).mpr
    rw [a,Pi.smul_apply,smul_eq_mul,mul_assoc,mul_comm (w i)]
  rw [transition_apply,h,map_smul,e,Pi.smul_apply,smul_eq_mul]
  by_cases t : r = j
  · subst j
    simp [mul_comm]
  simp [t,Ne.symm t]
end

end
end EPI.FastChain.Coarse
