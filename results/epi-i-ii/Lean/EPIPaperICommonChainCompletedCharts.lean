import EPIPaperICommonChainBranchFrames
import EPIPaperICommonChainTwistedRegularity
import Mathlib.Algebra.Polynomial.Taylor

/-! I, §7.1. The vertical inequalities are equivalent to regularity at the two completed branches in every character. The Taylor homomorphism provides actual frames. -/

namespace EPI.FastChain
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Coble.TwistedNode
variable {n : ℕ} {a b : ℤ} {d : ℕ → ℤ} {K : Type*} [Field K]

section
/-! On a chain with sharp endpoints the existential vertical inequalities are exactly two independent power divisibilities on every column. -/
variable {x y : K} {p q : ℕ → Polynomial K} {C : ℕ → ℕ → ℤ}
    {U W : ℕ → ℤ} {l : ℕ} {A B : ℤ}
universe u
variable {R S : Type u} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
  {g : Chart x p n R} {h : Chart y q n S}

theorem along_iff (w : ∀ i, i ≤ n → SharpPair l (C i) (U i) (W i)) :
    Along g h l C A B ↔ atLevel g.t A U g.coeff ∧ atLevel h.t B W h.coeff := by
  refine ⟨fun t => t.bounds w,?_⟩
  rintro ⟨u,v⟩ i
  obtain ⟨c,e,z,t,h₁,h₂⟩ := (w i (Nat.le_of_lt_succ i.isLt)).2 0
  refine Or.inr ⟨c,e,z.ge,t.ge,?_,?_⟩
  · rw [h₁,zero_sub,← sub_eq_add_neg]
    exact u i
  · rw [h₂,zero_sub,← sub_eq_add_neg]
    exact v i
end

section
/-! On completed coarse branch charts, node regularity on all columns is equivalent to the resolved-chain intersection conditions. -/
variable {x y : K} {p q : ℕ → Polynomial K} {C : ℕ → ℕ → ℤ}
    {U W : ℕ → ℤ} {l : ℕ} {A B : ℤ}
variable {g : Chart x p n (PowerSeries K)} {h : Chart y q n (PowerSeries K)}

def AtNode (g : Chart x p n (PowerSeries K)) (h : Chart y q n (PowerSeries K))
    (l : ℕ) (C : ℕ → ℕ → ℤ) (A B : ℤ) : Prop :=
  ∀ i : Fin (n+1), ∃ v : SpecialChart K,
    ReadsNode l (C i) A B (g.coeff i) (h.coeff i) v

theorem atNode_iff (u : g.t = PowerSeries.X) (v : h.t = PowerSeries.X)
    (w : ∀ i, i ≤ n → UnitTwist l (C i) (U i) (W i)) :
    AtNode g h l C A B ↔ Along g h l C A B := by
  rw [along_iff (U:=U) (W:=W) (fun i hi => (w i hi).sharp),u,v]
  unfold AtNode atLevel
  rw [← forall_and]
  exact forall_congr' fun i => (w i (Nat.le_of_lt_succ i.isLt)).paired_iff

theorem AtNode.unique_section (a : AtNode g h l C A B)
    (w : ∀ i, i ≤ n → UnitTwist l (C i) (U i) (W i)) :
    ∃! v : Fin (n+1) → SpecialChart K,
      ∀ i : Fin (n+1), ReadsNode l (C i) A B (g.coeff i) (h.coeff i) (v i) ∧ value K (v i) = 0 := by
  unfold AtNode at a
  choose v hv using a
  exact ⟨v,fun i => ⟨hv i,(hv i).vanishing (w i (Nat.le_of_lt_succ i.isLt))⟩,
    fun _ e => funext fun i => (e i).1.unique (hv i)⟩
end

section
/-! A literal completed branch chart from Taylor expansion, with any shear and independently chosen unit scalars. -/
open Polynomial EPI.Incidence.Coble.TwoWeights.BinaryFrame

def atPoint (x : K) : K[X] →+* PowerSeries K :=
  Polynomial.coeToPowerSeries.ringHom.comp (Polynomial.taylorAlgHom x).toRingHom

theorem atPoint_parameter (x : K) :
    atPoint x (X - C x) = PowerSeries.X := by
  change (taylor x (X-C x) : Polynomial K) = (PowerSeries.X : PowerSeries K)
  rw [taylor_X_sub_C]
  exact coe_X

def ofFrame {R : Type*} [CommRing R] [IsDomain R]
    (x : K) (p : ℕ → K[X]) (n : ℕ)
    (φ : K[X] →+* R) (hr : φ (X-C x) ≠ 0) (hc : ¬ IsUnit (φ (X-C x)))
    (M : ModuleCat R) (b : Module.Basis Bool R M)
    (f : R) (u v : Rˣ) : Chart x p n R :=
  let t := write (topScale (moved b f) u) n
    (fun i => (v:R) * φ (p i.val))
  { base := φ
    regular := hr
    closed := hc
    bundle := M
    split := b
    f := f
    top := u
    unit := v
    coeff := (write b n).symm t
    same := ((write b n).apply_symm_apply t).symm }

def completedChart (x : K) (p : ℕ → K[X]) (n : ℕ) (f : PowerSeries K)
    (u v : (PowerSeries K)ˣ) : Chart x p n (PowerSeries K) :=
  ofFrame x p n (atPoint x) (by rw [atPoint_parameter]; exact PowerSeries.X_ne_zero)
    (by
      rw [atPoint_parameter]
      intro h
      have h' := h.map PowerSeries.constantCoeff
      simp at h')
    (ModuleCat.of (PowerSeries K) (Bool → PowerSeries K)) (Pi.basisFun _ _) f u v

theorem completedChart_t (x : K) (p : ℕ → K[X]) (n : ℕ) (f : PowerSeries K)
    (u v : (PowerSeries K)ˣ) :
    (completedChart x p n f u v).t = PowerSeries.X :=
  atPoint_parameter x
end

end
end EPI.FastChain
