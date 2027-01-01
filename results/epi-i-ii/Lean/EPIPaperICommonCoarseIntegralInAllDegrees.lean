import EPIPaperICommonCoarseDiagonalComparison
import EPIPaperICommonCoarseBinaryTransport

/-! I, §7.5. Four integral entries on a rank-two normalization imply integrality in every degree including local units. -/

namespace EPI.FastChain.Coarse
noncomputable section
set_option autoImplicit false
universe u
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
open TauCeti.SymmetricAlgebra (homogeneousSubmoduleMapₛₗ)
variable {R S V W : Type u} [CommRing R] [CommRing S] {d : ℕ}

section
/-! I, §7.5. Remove a transition unit in the branch field without changing integrality. -/
open Pole
variable {K : Type u} [Field K] {x y : LaurentSeries K} {a b : ℤ}

def InSeries (z : LaurentSeries K) := ∃ f, seriesIn K f = z

theorem InSeries.mul (u : InSeries x) (v : InSeries y) : InSeries (x*y) := by
  obtain ⟨p,rfl⟩ := u
  obtain ⟨q,rfl⟩ := v
  exact ⟨p*q,map_mul _ _ _⟩

theorem InSeries.add (u : InSeries x) (v : InSeries y) : InSeries (x+y) := by
  obtain ⟨p,rfl⟩ := u
  obtain ⟨q,rfl⟩ := v
  exact ⟨p+q,map_add _ _ _⟩

theorem InSeries.neg (u : InSeries x) : InSeries (-x) := by
  obtain ⟨p,rfl⟩ := u
  exact ⟨-p,map_neg _ _⟩

theorem InSeries.sub (u : InSeries x) (v : InSeries y) : InSeries (x-y) := by
  rw [sub_eq_add_neg]
  exact u.add v.neg

theorem HasOrder.integral (u : HasOrder x a) (w : 0 ≤ a) : InSeries x := by
  obtain ⟨v,rfl⟩ := u
  exact ⟨v.val * PowerSeries.X ^ a.toNat,by
    rw [map_mul,map_pow,← zpow_natCast,Int.toNat_of_nonneg w]⟩

abbrev param (K : Type u) [Field K] := seriesIn K PowerSeries.X

theorem order_param (K : Type u) [Field K] (a : ℤ) :
    HasOrder (param K ^ a) a := ⟨1,by rw [Units.val_one,map_one,one_mul]⟩

theorem HasOrder.remove (u : HasOrder x a) (v : InSeries y) :
    InSeries (param K ^ a * (y / x)) := by
  rw [show param K ^ a * (y / x) = param K ^ a / x * y by ring]
  exact ((order_param K a).div u |>.integral (by omega)).mul v
end

section
/-! I, §7.5. An integral pair acts on every integral coefficient vector. The same assertion holds for the fixed subfield. -/
open Pole
variable {K : Type u} [Field K] {p : Two (LaurentSeries K)}

def IntegralPair (p : Two (LaurentSeries K)) : Prop :=
  ∀ i j, InSeries (p (std _ i) j)

theorem IntegralPair.act_integral (g : IntegralPair p)
    {x : Fin (d+1) → LaurentSeries K} (a : ∀ i, InSeries (x i)) :
    ∀ j, InSeries (act p d x j) := by
  unfold IntegralPair InSeries at g
  choose q h using g
  unfold InSeries at a
  choose v e using a
  have k : ∀ i j, seriesIn K (ofColumns q (std _ i) j) = p (std _ i) j := by
    intro i j
    rw [ofColumns_std,h]
  rw [show x = seriesIn K ∘ v from (funext e).symm,act_map (seriesIn K) _ p k]
  exact fun j => ⟨_,rfl⟩

theorem act_fixed (ρ : LaurentSeries K →+* LaurentSeries K)
    (g : ∀ i j, ρ (p (std _ i) j) = p (std _ i) j)
    {x : Fin (d+1) → LaurentSeries K} (a : ∀ i, ρ (x i) = x i) :
    ∀ j, ρ (act p d x j) = act p d x j := by
  have q := act_map ρ p p g x
  rw [show ρ ∘ x = x from funext a] at q
  exact fun j => congrFun q.symm j
end

section
/-! I, §7.5. The exponents of all columns follow from two diagonal matrices on pairs. -/
open Pole
variable {K : Type u} [Field K] {p : Two (LaurentSeries K)}

theorem level_param (K : Type u) [Field K] (a b z : ℤ) (j : Fin (d+1)) :
    level (param K ^ a) (param K ^ b) d j * param K ^ z =
      param K ^ columnWeight a b z d j := by
  simp only [level,columnWeight,← zpow_natCast (param K ^ a),← zpow_natCast (param K ^ b),
    ← zpow_mul,← zpow_add₀ (show param K ≠ 0 from variable_ne_zero)]
  congr 1
  ring

theorem level_cancel (K : Type u) [Field K] (a b z : ℤ) (j : Fin (d+1)) :
    level (param K ^ (-a)) (param K ^ (-b)) d j *
      param K ^ columnWeight a b z d j = param K ^ z := by
  rw [level_param]
  congr 1
  unfold columnWeight
  ring

def normalized (p : Two (LaurentSeries K)) (a b u v : ℤ) : Two (LaurentSeries K) :=
  (diagonal (param K ^ a) (param K ^ b)).comp
    (p.comp (diagonal (param K ^ (-u)) (param K ^ (-v))))
end

section
/-! I, §7.5. A single integral two by two matrix ensures integral transitions of every corrected power and absorbs arbitrary local units. -/
open Pole
variable {K : Type u} [Field K] {p : Two (LaurentSeries K)}

theorem act_normalized (p : Two (LaurentSeries K)) (a b u v z : ℤ)
    (x : Fin (d+1) → LaurentSeries K) :
    act (normalized p a b u v) d
      (fun i => param K ^ columnWeight u v z d i * x i) =
      fun j => param K ^ columnWeight a b z d j * act p d x j := by
  rw [normalized,scaled_columns]
  have h : (fun i => level (param K ^ (-u)) (param K ^ (-v)) d i *
      (param K ^ columnWeight u v z d i * x i)) = (param K ^ z) • x := by
    funext i
    rw [← mul_assoc,level_cancel]
    rfl
  rw [h,map_smul]
  funext i
  rw [Pi.smul_apply,smul_eq_mul,← mul_assoc,level_param]

theorem normalized_integral {a b u v z : ℤ}
    (g : IntegralPair (normalized p a b u v))
    {w x : Fin (d+1) → LaurentSeries K}
    (h : ∀ i, HasOrder (w i) (columnWeight u v z d i))
    (t : ∀ j, InSeries (x j)) :
    ∀ j, InSeries (param K ^ columnWeight a b z d j * act p d (fun i => x i / w i) j) := by
  have e := g.act_integral (x:=fun i => param K ^ columnWeight u v z d i * (x i / w i))
    (fun i => (h i).remove (t i))
  rw [act_normalized p a b u v z (fun i => x i / w i)] at e
  exact e
end

end
end EPI.FastChain.Coarse
