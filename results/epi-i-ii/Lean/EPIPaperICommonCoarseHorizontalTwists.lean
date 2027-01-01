import EPIPaperICommonCoarseRegularAndFlat
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import EPIPaperICommonCoarseNodeCharts

/-! I, §7.5. The same signed expression in actual graph ideals supplies its generic class, ordinary class and completed characters. -/

namespace EPI.FastChain.Coarse
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed Opposite
open Scheme.Modules TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}} {M N P : X.Modules} {U V : X.Opens} {x : X}

section
/-! I, §7.5. Signed expressions in ordinary lines and actual ideals of horizontal sections. -/
open LineBundleClass
variable {ι : Type} [DecidableEq ι] {I : ι → X.IdealSheafData}
  {A B : LineBundleClass X} {d l : ι → ℤ}

/-- A concrete expression in ordinary lines and ideals of horizontal
sections. The signed list records pole orders, so the ideal of a section
has coefficient −1. Keeping the expression allows simultaneous induction
at both nodes, at the marked point and on the generic curve. -/
inductive Twist (I : ι → X.IdealSheafData) :
    LineBundleClass X → (ι → ℤ) → X.Modules → Prop
  | unit : Twist I 1 0 (𝟙_ X.Modules)
  | line (L : InvertibleSheaf X) : Twist I (mk L) 0 L.obj
  | ideal (i : ι) : Twist I 1 (Pi.single i (-1)) (I i).sheaf
  | hom {A B : LineBundleClass X} {d l : ι → ℤ} {M N : X.Modules} :
      Twist I A d M → Twist I B l N → Twist I (A⁻¹*B) (l-d) (homSheaf M N)

theorem Twist.dual (e : Twist I A d M) : Twist I A⁻¹ (-d) (dualOf M) := by
  simpa only [mul_one,zero_sub,dualOf] using e.hom .unit

theorem Twist.prod (e : Twist I A d M) (g : Twist I B l N) :
    Twist I (A*B) (d+l) (product M N) := by
  simpa only [inv_inv,sub_neg_eq_add,add_comm l d,product] using e.dual.hom g

theorem Twist.regular (e : Twist I A d M) : Regular M := by
  induction e with
  | unit => exact regular_unit X
  | line L => exact regular_line L
  | ideal i => exact regular_ideal _
  | hom _ _ _ b => exact b.hom _

theorem Twist.finite [IsLocallyNoetherian X] (e : Twist I A d M) :
    M.IsFinitePresentation := by
  induction e with
  | unit => exact finite_unit X
  | line L => exact isFinitePresentation_of_isInvertible _
  | ideal i => exact finite_ideal _
  | hom _ _ a b => exact finite_hom _ _
end

section
/-! I, §7.5. Simultaneously realize every signed horizontal divisor, with no Cartier assumption at the nodes. -/
open LineBundleClass
variable {ι : Type} [DecidableEq ι] {I : ι → X.IdealSheafData}
  {A B : LineBundleClass X} {d l : ι → ℤ}

theorem Twist.pow (e : Twist I 1 d M) (n : ℕ) :
    ∃ N : X.Modules, Twist I 1 (n • d) N := by
  induction n with
  | zero => rw [zero_smul]; exact ⟨_,.unit⟩
  | succ n t =>
    obtain ⟨N,v⟩ := t
    rw [succ_nsmul]
    exact ⟨_,by simpa only [one_mul] using v.prod e⟩

theorem Twist.zpow (e : Twist I 1 d M) (n : ℤ) :
    ∃ N : X.Modules, Twist I 1 (n • d) N := by
  cases n with
  | ofNat n => simpa only [Int.ofNat_eq_natCast,natCast_zsmul] using e.pow n
  | negSucc n =>
    obtain ⟨N,v⟩ := e.pow (n+1)
    rw [Int.negSucc_eq,neg_smul,← Nat.cast_succ,natCast_zsmul]
    exact ⟨_,by simpa only [inv_one] using v.dual⟩

theorem single_twist (I : ι → X.IdealSheafData) (i : ι) (n : ℤ) :
    ∃ N : X.Modules, Twist I 1 (Pi.single i n) N := by
  obtain ⟨N,v⟩ := (Twist.ideal (I:=I) i).zpow (-n)
  have t : (-n) • (Pi.single i (-1) : ι → ℤ) = Pi.single i n := by
    ext j
    by_cases h : j = i <;> simp [h]
  exact ⟨N,t ▸ v⟩

theorem finite_twist (I : ι → X.IdealSheafData) (d : ι → ℤ) (s : Finset ι) :
    ∃ N : X.Modules, Twist I 1 (∑ i ∈ s, Pi.single i (d i)) N := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact ⟨_,.unit⟩
  | @insert i s hi t =>
    obtain ⟨M,e⟩ := single_twist I i (d i)
    obtain ⟨N,v⟩ := t
    rw [Finset.sum_insert hi]
    exact ⟨_,by simpa only [one_mul] using e.prod v⟩

theorem twist [Fintype ι] (I : ι → X.IdealSheafData) (A : LineBundleClass X) (d : ι → ℤ) :
    ∃ N : X.Modules, Twist I A d N := by
  obtain ⟨L,rfl⟩ := mk_surjective A
  obtain ⟨M,h⟩ := finite_twist I d Finset.univ
  have t : (∑ i, Pi.single i (d i)) = d := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [t] at h
  exact ⟨_,by simpa only [mul_one,zero_add] using (Twist.line L).prod h⟩
end

section
/-! I, §7.5. The class after flat pullback, including on the ordinary locus. -/
open LineBundleClass
variable {ι : Type} [DecidableEq ι] {I : ι → X.IdealSheafData}
  {A B : LineBundleClass X} {d l : ι → ℤ}
variable [Fintype ι] [IsLocallyNoetherian X] (p : Y ⟶ X) [Flat p]

/-- Evaluate the same expression along *any* flat map for which the
chosen ideals have the indicated classes. This covers both the generic
curve and arbitrary ordinary opens disjoint from all graphs. -/
theorem Twist.along (t : Twist I A d M) (D : ι → LineBundleClass Y)
    (h : ∀ i, Along p (I i).sheaf (D i)⁻¹) :
    Along p M (LineBundleClass.pullback p A * ∏ i, D i ^ d i) := by
  induction t with
  | unit => simpa using along_unit p
  | line L => simpa using along_line p L
  | ideal i =>
    rw [LineBundleClass.pullback_one,one_mul,Finset.prod_eq_single i]
    · simpa using h i
    · intro b _ e
      simp [Pi.single_eq_of_ne e]
    · simp
  | @hom A B d l M N a b ea eb =>
    have := a.finite
    have u : (∏ i, D i ^ (l-d) i) = (∏ i, D i ^ l i) / (∏ i, D i ^ d i) := by
      simp only [Pi.sub_apply,zpow_sub,div_eq_mul_inv,Finset.prod_mul_distrib,Finset.prod_inv_distrib]
    rw [u,LineBundleClass.pullback_mul,LineBundleClass.pullback_inv]
    convert ea.hom eb using 1
    simp only [div_eq_mul_inv,mul_inv_rev,mul_assoc,mul_left_comm,mul_comm]
end

section
/-! I, §7.5. The original residual class on every ordinary open disjoint from the horizontal sections. -/
open LineBundleClass
variable {ι : Type} [DecidableEq ι] {I : ι → X.IdealSheafData}
  {A B : LineBundleClass X} {d l : ι → ℤ}
variable [Fintype ι] [IsLocallyNoetherian X] (p : Y ⟶ X) [Flat p]

omit [IsLocallyNoetherian X] in
theorem along_disjoint {J : X.IdealSheafData} (g : ⊤ ≤ p ⁻¹ᵁ J.support.compl) :
    Along p J.sheaf 1 := by
  have z : J.comap p = ⊤ := (J.comap_eq_top_iff p).mpr (top_unique g)
  refine ⟨InvertibleSheaf.trivial Y,⟨@asIso _ _ _ _ (J.pullbackSheafHom p)
    (J.isIso_pullbackSheafHom_of_flat p) ≪≫ ?_⟩,mk_trivial⟩
  rw [z]
  exact asIso (⊤ : Y.IdealSheafData).sheafι ≪≫ (InvertibleSheaf.trivialObjIsoUnit Y).symm

theorem Twist.away (e : Twist I A d M) (g : ∀ i, ⊤ ≤ p ⁻¹ᵁ (I i).support.compl) :
    Along p M (LineBundleClass.pullback p A) := by
  have t (i : ι) : Along p (I i).sheaf (1 : LineBundleClass Y)⁻¹ := by
    rw [inv_one]; exact along_disjoint p (g i)
  simpa only [one_zpow,Finset.prod_const_one,mul_one] using e.along p _ t
end

section
/-! I, §7.5. The node weights on the same coherent sheaf that has the prescribed generic and ordinary restrictions. -/
open IsLocalRing EPI.Incidence.Coble.TwistedNode Specialization Plumbing Descent
variable {K : Type u} [Field K] {π : X ⟶ Spec (.of (PowerSeries K))}
    {f : formalRing (X.presheaf.stalk x) →+* SpecialChart K}
    {p q : formalRing (X.presheaf.stalk x)} {m j : ℕ} {ξ : K}
    (s : Uniformization (localBase π x) f p q m) (h : IsPrimitiveRoot ξ m)
    {a b : ℤ}
attribute [local instance] weightModule

open LineBundleClass
variable {ι : Type} [DecidableEq ι] {I : ι → X.IdealSheafData}
  {A B : LineBundleClass X} {d l : ι → ℤ}
variable [Fintype ι] [IsLocallyNoetherian X]

def character (w : ι → ℕ) (d : ι → ℤ) : ℤ :=
  - ∑ i, (w i : ℤ) * d i

/-- The coefficients of invariant sections have the opposite character
to the generator. Apply this to the same expression separately at the
two actual nodes, with different weights and indices. -/
theorem Twist.chart (t : Twist I A d M) (w : ι → ℕ) (hw : ∀ i, w i < m)
    (g : ∀ i, Nonempty (Descent.AtNode s h (w i) (I i))) :
    Nonempty (Chart s h M (character w d)) := by
  induction t with
  | unit =>
    rw [show character w 0 = 0 by simp [character]]
    exact ⟨unitChart s h⟩
  | line L =>
    rw [show character w 0 = 0 by simp [character]]
    exact ⟨lineChart s h L⟩
  | ideal i =>
    have t : character w (Pi.single i (-1)) = w i := by
      unfold character
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ e; simp [Pi.single_eq_of_ne e]
      · simp
    rw [t]
    exact ⟨idealChart s h (g i).some (hw i)⟩
  | @hom A B d l M N a b ea eb =>
    have := a.finite
    have := b.finite
    have t : character w (l-d) = character w l - character w d := by
      simp only [character,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]; abel
    rw [t]
    exact ⟨homChart s h ea.some eb.some⟩
end

end
end EPI.FastChain.Coarse
