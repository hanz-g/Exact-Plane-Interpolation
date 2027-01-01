import EPIPaperICommonCoarseOrdinaryTransitions
import EPIPaperICommonOverlapIdealOffSupport
import EPIPaperICommonCoarseHorizontalTwists

/-! I, §7.5. Read all signed horizontal corrections of the same total sheaf in one ordinary frame, with two branch orders per node. -/

namespace EPI.FastChain.Coarse
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed Opposite
open Scheme.Modules TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}} {M N P : X.Modules} {U V : X.Opens} {x : X}
open IsLocalRing EPI.Incidence.Coble.TwistedNode Specialization Plumbing Descent
variable {K : Type u} [Field K] {π : X ⟶ Spec (.of (PowerSeries K))}
    {f : formalRing (X.presheaf.stalk x) →+* SpecialChart K}
    {p q : formalRing (X.presheaf.stalk x)} {m j : ℕ} {ξ : K}
    (s : Uniformization (localBase π x) f p q m) (h : IsPrimitiveRoot ξ m)
    {a b : ℤ}
attribute [local instance] weightModule

section
/-! I, §7.5. Exact orders of the two restrictions of a graph equation, including the trivial graph. -/
open Pole
variable {v w : LaurentSeries K} {d e : ℤ}

theorem HasOrder.monomial (n : ℕ) :
    HasOrder (seriesIn K (PowerSeries.X ^ n)) (n:ℤ) :=
  ⟨1,by rw [Units.val_one,map_one,one_mul,zpow_natCast,map_pow]⟩

theorem HasOrder.neg (a : HasOrder v d) : HasOrder (-v) d := by
  obtain ⟨t,rfl⟩ := a
  exact ⟨-t,by rw [Units.val_neg,map_neg,neg_mul]⟩

theorem HasOrder.pow (a : HasOrder v d) (n : ℕ) : HasOrder (v^n) (n*d) := by
  induction n with
  | zero => rw [pow_zero,Nat.cast_zero,zero_mul];exact .one
  | succ n e =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact e.mul a

theorem HasOrder.zpow (a : HasOrder v d) (n : ℤ) : HasOrder (v^n) (n*d) := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast,zpow_natCast];exact a.pow n
  | negSucc n =>
    rw [Int.negSucc_eq,← Nat.cast_succ,zpow_neg,zpow_natCast,neg_mul]
    exact (a.pow _).inv

def graphOrder (m : ℕ) (b : Fin 2) (j : ℕ) : ℕ :=
  if b = 0 then (if j = 0 then 0 else m-j) else j

theorem equationOrder (hj : j < m) (b : Fin 2) :
    HasOrder (seriesIn K (nodeBranch K b (specialize K (equationAt K m j))))
      (graphOrder m b j) := by
  by_cases v : j = 0
  · simpa only [v,equationAt,ite_true,map_one,graphOrder,ite_self,Nat.cast_zero] using
      (HasOrder.one (K:=K))
  have z := graphEquation_branch_values (K:=K) m j (Nat.pos_of_ne_zero v) hj
  rw [equationAt,ite_eq_right v]
  change HasOrder (seriesIn K (branch K b (graphEquation K m j))) _
  rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
  · rw [z.1]
    simpa [graphOrder,v] using (HasOrder.monomial (K:=K) (m-j))
  rw [z.2,map_neg]
  exact (HasOrder.monomial j).neg
end

section
/-! I, §7.5. Read a horizontal ideal with the opposite order to its graph equation. -/
open Pole Overlap
variable {i : Y ⟶ X} {T : Y.Opens} {s h} {d e : ℤ}
variable [IsLocallyNoetherian X] {I : X.IdealSheafData}

theorem Branch.ideal (u : Branch i T U s) (g : T ≤ i ⁻¹ᵁ I.support.compl)
    (e : Descent.AtNode s h j I) (hj : j < m) :
    u.Order (fibreIdeal g) (idealChart s h e hj) (-(graphOrder m u.side j : ℤ)) := by
  have a := equationOrder (K:=K) hj u.side
  refine ⟨_,a.inv,fun z => ?_⟩
  have v : seriesIn K (nodeBranch K u.side (specialize K (equationAt K m j))) *
      u.read (idealChart s h e hj) z = u.ordinary (fibreIdeal g) z := by
    unfold read ordinary
    rw [← map_mul,← map_mul,← map_mul,idealChart_germ,fibreIdeal_value]
    exact (u.scalar (I.sheafι.app U z)).symm
  rw [← v,inv_mul_cancel_left₀ a.ne]
end

section
/-! I, §7.5. Induct on an arbitrary finite signed list through the Hom operation. -/
open Overlap
variable {ι : Type} [DecidableEq ι] [Fintype ι]

/-- Induction for signed horizontal corrections using only the ideal
generator, the unit and Hom. -/
theorem signed_induction (P : (ι → ℤ) → Prop) (e : P 0)
    (a : ∀ i, P (Pi.single i (-1))) (f : ∀ d l, P d → P l → P (l-d))
    (d : ι → ℤ) : P d := by
  have neg {d} (h : P d) : P (-d) := by simpa only [zero_sub] using f d 0 h e
  have add {d l} (h : P d) (k : P l) : P (l+d) := by
    simpa only [sub_neg_eq_add] using f (-d) l (neg h) k
  have nat (d) (h : P d) (n : ℕ) : P (n • d) := by
    induction n with
    | zero => simpa using e
    | succ _ ih => rw [succ_nsmul]; exact add h ih
  have int (d) (h : P d) (n : ℤ) : P (n • d) := by
    cases n with
    | ofNat n => rw [Int.ofNat_eq_natCast,natCast_zsmul];exact nat d h n
    | negSucc n =>
      rw [Int.negSucc_eq,neg_smul,← Nat.cast_succ,natCast_zsmul]
      exact neg (nat d h _)
  have single (i : ι) : P (Pi.single i (d i)) := by
    have v : (-d i) • (Pi.single i (-1) : ι → ℤ) = Pi.single i (d i) := by
      ext j
      by_cases h : j = i <;> simp [h]
    rw [← v]
    exact int _ (a i) _
  have sum (F : Finset ι) : P (∑ i ∈ F, Pi.single i (d i)) := by
    induction F using Finset.induction_on with
    | empty => simpa using e
    | @insert i F h ih => rw [Finset.sum_insert h]; exact add ih (single i)
  have r : (∑ i, Pi.single i (d i)) = d := by ext j; simp [Finset.sum_apply,Pi.single_apply]
  exact r ▸ sum Finset.univ
end

section
/-! I, §7.5. A single ordinary generator and simultaneous comparisons on every applicable branch. -/
open Overlap
variable {ι : Type} [DecidableEq ι] [Fintype ι]
variable {i : Y ⟶ X} {T : Y.Opens} {I : ι → X.IdealSheafData} {d l : ι → ℤ}
    [IsLocallyNoetherian X]

def amount (m : ℕ) (b : Fin 2) (w : ι → ℕ) (d : ι → ℤ) : ℤ :=
  ∑ j, (graphOrder m b (w j) : ℤ) * d j

/-- A single choice of ordinary frame. At any node, a single completed
coordinate then works for both branches and all principal overlaps. -/
def Corrected (π : X ⟶ Spec (.of (PowerSeries K))) (i : Y ⟶ X)
    (T : Y.Opens) (I : ι → X.IdealSheafData) (d : ι → ℤ) : Prop :=
  ∃ M : X.Modules, Twist I 1 d M ∧ ∃ v : OnFibre i M T,
    ∀ {x : X} {f : formalRing (X.presheaf.stalk x) →+* SpecialChart K}
      {p q : formalRing (X.presheaf.stalk x)} {m : ℕ} {ξ : K}
      (s : Uniformization (localBase π x) f p q m) (h : IsPrimitiveRoot ξ m)
      (w : ι → ℕ), (∀ j, w j < m) → (∀ j, Nonempty (Descent.AtNode s h (w j) (I j))) →
      ∃ r : Chart s h M (character w d),
        ∀ {U : X.Opens} (b : Branch i T U s), b.Order v r (amount m b.side w d)

omit [IsLocallyNoetherian X] in
theorem Corrected.zero : Corrected π i T I 0 := by
  refine ⟨_,.unit,fibreUnit i T,fun s h w _ _ => ?_⟩
  rw [show character w 0 = 0 by simp [character]]
  exact ⟨unitChart s h,fun b => by simpa [amount] using b.unit h⟩
end

section
/-! I, §7.5. All signed corrections with one generator rather than independent frames for the two nodes. -/
open Overlap
variable {ι : Type} [DecidableEq ι] [Fintype ι]
variable {i : Y ⟶ X} {T : Y.Opens} {I : ι → X.IdealSheafData} {d l : ι → ℤ}
    [IsLocallyNoetherian X]

theorem Corrected.ideal (j : ι) (v : T ≤ i ⁻¹ᵁ (I j).support.compl) :
    Corrected π i T I (Pi.single j (-1)) := by
  refine ⟨_,.ideal j,fibreIdeal v,?_⟩
  intro x f p q m ξ s h w hw e
  have t : character w (Pi.single j (-1)) = (w j : ℤ) := by
    unfold character
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ a; simp [Pi.single_eq_of_ne a]
    · simp
  rw [t]
  refine ⟨idealChart s h (e j).some (hw j),fun b => ?_⟩
  have r : amount m b.side w (Pi.single j (-1)) = -(graphOrder m b.side (w j) : ℤ) := by
    unfold amount
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ a; simp [Pi.single_eq_of_ne a]
    · simp
  rw [r]
  exact b.ideal v (e j).some (hw j)

theorem Corrected.sub [IsClosedImmersion i] (a : Corrected π i T I d) (b : Corrected π i T I l) :
    Corrected π i T I (l-d) := by
  obtain ⟨M,p,v,ev⟩ := a
  obtain ⟨N,q,u,eu⟩ := b
  have := p.finite
  have := q.finite
  refine ⟨_,by simpa only [inv_one,one_mul] using p.hom q,v.hom u,?_⟩
  intro x f a b m ξ s h w hw e
  obtain ⟨r,t⟩ := ev s h w hw e
  obtain ⟨k,z⟩ := eu s h w hw e
  have c : character w (l-d) = character w l - character w d := by
    simp only [character,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]; abel
  rw [c]
  refine ⟨homChart s h r k,fun b => ?_⟩
  simpa only [amount,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib] using (t b).hom (z b)

theorem corrected [IsClosedImmersion i] (v : ∀ j, T ≤ i ⁻¹ᵁ (I j).support.compl) :
    Corrected π i T I d :=
  signed_induction _ .zero (fun j => .ideal j (v j)) (fun _ _ a b => a.sub b) d
end

end
end EPI.FastChain.Coarse
