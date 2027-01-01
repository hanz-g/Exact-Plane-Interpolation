import EPIPaperICommonChainShear
import EPIPaperICommonChainCubicFlags
import EPIPaperICommonChainPrescribedRanks

/-! The single frame reads the exact pole arrays at all four branches. -/

namespace EPI.FastChain
noncomputable section
set_option autoImplicit false
open Polynomial Finset
universe u
variable {R : Type u} [CommRing R] {x y u v t : R} {i j m n : ℕ}

section
/-! Signed pole arrays in the original and the reversed orders. -/
variable {P : ℕ → ℤ} {H : ℤ} {z s : ℚ} {a b : Fin (n+1) → R}

def atLevel (t : R) (H : ℤ) (P : ℕ → ℤ) (a : Fin (n+1) → R) :=
  ∀ i : Fin (n+1), t^((H-P i.val).toNat) ∣ a i

def revLevel (n : ℕ) (P : ℕ → ℤ) (j : ℕ) := P (n-j)

theorem level_iff (hP : ∀ j ≤ n, P j=⌊ramp z s j⌋) :
    atLevel t H P a ↔ Allowed t H z s a := by
  unfold atLevel Allowed loss
  exact forall_congr' fun i => by rw [hP _ (by omega)]

theorem atLevel_rev :
    atLevel t H P (a ∘ Fin.rev) ↔ atLevel t H (revLevel n P) a := by
  constructor
  · intro h i
    have u := h i.rev
    simpa only [Function.comp_apply,Fin.rev_rev,show i.rev.val=n-i.val by
      rw [Fin.val_rev];omega,revLevel] using u
  intro h i
  have u := h i.rev
  simpa only [Function.comp_apply,revLevel,show i.rev.val=n-i.val by
    rw [Fin.val_rev];omega,Nat.sub_sub_self (show i.val ≤ n by omega)] using u

theorem rev_atLevel :
    atLevel t H (revLevel n P) (a ∘ Fin.rev) ↔ atLevel t H P a := by
  rw [atLevel_rev]
  exact forall_congr' fun i => by
    simp only [revLevel,Nat.sub_sub_self (show i.val ≤ n by omega)]

theorem reverse_slope (h : ∀ j ≤ n, P j=⌊ramp z (-s) j⌋) :
    ∀ j ≤ n, revLevel n P j=⌊ramp (z-n*s) s j⌋ := by
  intro j hj
  rw [revLevel,h _ (Nat.sub_le _ _),ramp,ramp,Nat.cast_sub hj]
  congr 1
  ring
end

section
/-! The same central shear realizes unchanged or complementary pole arrays according to its branch value. -/
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
open Module
variable {V : ModuleCat.{u} R} {B D : Basis Bool R V} {a b : Fin (n+1) → R}

variable [IsDomain R] {P : ℕ → ℤ} {H : ℤ} {z s : ℚ} {r : R}

theorem start_level (hP : ∀ j ≤ n, P j=⌊ramp z s j⌋)
    (hs : 0<s) (hu : s<1) (ht : t ≠ 0) (hr : t ∣ r)
    (hc : write (moved D r) n a = write D n b) :
    atLevel t H P a ↔ atLevel t H P b := by
  rw [level_iff hP,level_iff hP]
  exact (flags r hc ht hs hu H).1 hr

theorem second_level (hP : ∀ j ≤ n, P j=⌊ramp z s j⌋)
    (hs : 0<s) (hu : s<1) (ht : t ≠ 0) (hr : t ∣ 1-r)
    (hc : write (moved D r) n a = write D n b) :
    atLevel t H P a ↔ atLevel t H (revLevel n P) b := by
  rw [← atLevel_rev,level_iff hP,level_iff hP]
  exact (flags r hc ht hs hu H).2.1 hr

theorem fourth_level (hP : ∀ j ≤ n, P j=⌊ramp z (-s) j⌋)
    (hs : 0<s) (hu : s<1) (ht : t ≠ 0) (hr : t ∣ 1+r)
    (hc : write (moved D r) n a = write D n b) :
    atLevel t H P a ↔ atLevel t H (revLevel n P) b := by
  rw [← rev_atLevel (a:=a),level_iff (reverse_slope hP),level_iff (reverse_slope hP)]
  exact (flags r hc ht hs hu H).2.2 hr
end

section
/-! The real slope box gives the signed rational ramps for the same four integer arrays. -/
open EPI.Incidence.Coble EPI.Mixed EPI.Moment EPI.Moment.Rotation EPI.Moment.Rotation.Wide
variable {p : Problem} {m₀ : Ten → ℤ} {μ : ℤ} {l s : ℚ}
  {P : Fin 3 → ℕ → ℤ} {R : ℕ → ℤ}

def HasRamp (n : ℕ) (P : ℕ → ℤ) (s : ℚ) : Prop :=
  ∃ z : ℚ, ∀ j ≤ n, P j = ⌊ramp z s j⌋

theorem Fits.ramps (h : Fits p m₀ μ P R l s) (hp : 0 < p.a) :
    HasRamp p.n (P 0) l ∧ HasRamp p.n (P 1) l ∧
    HasRamp p.n (P 2) (1-s) ∧ HasRamp p.n R (-s) := by
  let k : ℚ := (p.n:ℚ)/4+p.ν/2
  let ξ : ℚ := theta m₀+μ*(p.n:ℚ)/2
  have hv (j : ℕ) (hj : j ≤ p.n) := h.2.2.2.2 j (by unfold Problem.n at hj;omega)
  refine ⟨⟨k-l*p.n/2,fun j hj => ?_⟩,⟨-k-l*p.n/2,fun j hj => ?_⟩,
    ⟨9*p.n/2-ξ-(1-s)*p.n/2,fun j hj => ?_⟩,⟨ξ+s*p.n/2,fun j hj => ?_⟩⟩
  · rw [← (hv j hj).1.floor,← Rat.floor_cast (α:=ℝ)]
    unfold Problem.κ Problem.c ramp k
    push_cast
    congr 1
    ring
  · rw [← (hv j hj).2.1.floor,← Rat.floor_cast (α:=ℝ)]
    unfold Problem.κ Problem.c ramp k
    push_cast
    congr 1
    ring
  · rw [← (hv j hj).2.2.1.floor,← Rat.floor_cast (α:=ℝ)]
    unfold pole3 Problem.c phase ramp ξ
    push_cast
    congr 1
    ring
  rw [← (hv j hj).2.2.2.floor,← Rat.floor_cast (α:=ℝ)]
  unfold pole4 Problem.c phase ramp ξ
  push_cast
  congr 1
  ring
end

section
/-! A single central frame reads the four actual arrays over arbitrary branch rings. -/
open EPI.Incidence.Coble.TwoWeights.BinaryFrame Module
open EPI.Incidence.Coble EPI.Mixed EPI.Moment EPI.Moment.Rotation EPI.Moment.Rotation.Wide
variable {K : Type*} [Field K] {f : K[X]} {A B C₀ D₀ : K}
  {p : Problem} {m₀ : Ten → ℤ} {μ : ℤ} {l s : ℚ}
  {P : Fin 3 → ℕ → ℤ} {Q : ℕ → ℤ}

def Reads (f : K[X]) (w : K) (n : ℕ) (U W : ℕ → ℤ) :=
  ∀ {S : Type u} [CommRing S] [IsDomain S] (φ : K[X] →+* S), φ (X-C w) ≠ 0 →
    ∀ {V : ModuleCat.{u} S} (D : Basis Bool S V) {a b : Fin (n+1) → S},
      write (moved D (φ f)) n a = write D n b →
      ∀ H : ℤ, atLevel (φ (X-C w)) H U a ↔ atLevel (φ (X-C w)) H W b

structure Table (f : K[X]) (A B C₀ D₀ : K) (n : ℕ) (P : Fin 3 → ℕ → ℤ)
    (Q : ℕ → ℤ) : Prop where
  first : Reads.{u} f A n (P 0) (P 0)
  second : Reads.{u} f B n (P 1) (revLevel n (P 1))
  third : Reads.{u} f C₀ n (P 2) (P 2)
  fourth : Reads.{u} f D₀ n Q (revLevel n Q)

theorem Fits.table (h : Fits p m₀ μ P Q l s) (hp : 0 < p.a)
    (hf : Switches f A B C₀ D₀) : Table.{u} f A B C₀ D₀ p.n P Q := by
  obtain ⟨⟨_,h1⟩,⟨_,h2⟩,⟨_,h3⟩,⟨_,h4⟩⟩ := h.ramps hp
  have hl : 0 < l := by exact_mod_cast h.1
  have hl' : l < 1 := by exact_mod_cast h.2.1
  have hs : 0 < s := by exact_mod_cast h.2.2.1
  have hs' : s < 1 := by exact_mod_cast h.2.2.2.1
  constructor <;> intro S _ _ φ ht V D a b hc H
  · exact start_level h1 hl hl' ht (hf.localizations φ).1 hc
  · exact second_level h2 hl hl' ht (hf.localizations φ).2.1 hc
  · exact start_level h3 (sub_pos.mpr hs') (by linarith only [hs]) ht
      (hf.localizations φ).2.2.1 hc
  exact fourth_level h4 hs hs' ht (hf.localizations φ).2.2.2 hc
end

end
end EPI.FastChain
