import EPIPaperICommonEqualChainTwoNodeSource

/-! I, §§7.1–7.5. Arbitrary contact length and the exact flag test over any branch. In particular, for the prescribed order profile the third infinitesimal direction is enough in both directions. -/

namespace EPI.FastChain.EqualRay
noncomputable section
set_option autoImplicit false
open Finset Polynomial Module
open EPI.Moment EPI.Moment.Rotation EPI.Moment.Rotation.Wide
open EPI.Incidence.Coble EPI.Mixed
universe u v
variable {K : Type u} [Field K] {d n : ℕ}
  {b : Fin 3 → K} {E : ℤ} {p : ℕ → K[X]}
  {t : EPI.Moment.Rotation.Model d n} {S : Subdivision t} {N : ℕ}

section
/-! Arbitrary direction length. The contact class detects exactly the translated divisibilities, over an arbitrary commutative ring. -/
open EPI.Incidence.Coble.ActualTail TwoWeights TwoWeights.BinaryFrame
variable {m k : ℕ} {w : ℕ → ℕ} {R : Type v} [CommRing R]
  {V : ModuleCat.{v} R} {B D : Basis Bool R V} {x : R}

theorem translated_iff {a y : Fin (m+1) → R} (hw : Monotone w) (hs : ∀ i, w (i+1) ≤ w i+k)
    (h : write B m a = write D m y) (hc : D.repr (B true - B false) true ∈ Ideal.span {x} ^ k) :
    y ∈ flag (Ideal.span {x}) w m ↔
      ∀ i : Fin (m+1), x^(w (m-i.val)) ∣ ∑ j : Fin (m+1), (j.val.choose i.val:R)*a j := by
  obtain ⟨G,e,f⟩ := difference_basis B
  let z := (write G m).symm (write D m y)
  have he : write G m z = write D m y := (write G m).apply_symm_apply _
  rw [← e] at hc
  rw [← direction_iff hw hs G D hc he]
  have c (i : Fin (m+1)) :
      z i.rev ∈ Ideal.span {x} ^ w i.rev.val ↔
        x^(w (m-i.val)) ∣ ∑ j : Fin (m+1), (j.val.choose i.val:R)*a j := by
    rw [← translate_frame e f (h.trans he.symm) i,
      show i.rev.val = m - i.val by rw [Fin.val_rev];omega,Ideal.span_singleton_pow,Ideal.mem_span_singleton]
  constructor
  · exact fun u i => (c i).mp (u i.rev)
  · intro u i
    have v := (c i.rev).mpr (u i.rev)
    rwa [Fin.rev_rev] at v
end

section
/-! The equivalence reflects along any branch ring map to a domain taking the parameter to a nonzero nonunit. -/
open EPI.Incidence.Coble.ActualTail TwoWeights TwoWeights.BinaryFrame
variable {m k : ℕ} {w : ℕ → ℕ} {R : Type v} [CommRing R]
  {V : ModuleCat.{v} R} {B D : Basis Bool R V} {x : R}
variable [IsDomain R] {φ : K[X] →+* R} {c : Rˣ}

theorem horizontal_iff {y : Fin (m+1) → R} (hw : Monotone w) (hs : ∀ i, w (i+1) ≤ w i+k)
    (hx : φ X ≠ 0) (hu : ¬ IsUnit (φ X))
    (h : write B m (fun j => (c:R) * φ (p j)) = write D m y)
    (hc : D.repr (B true - B false) true ∈ Ideal.span {φ X} ^ k) :
    y ∈ flag (Ideal.span {φ X}) w m ↔
      ∀ i : Fin (m+1), X^(w (m-i.val)) ∣ translated (m+1) i p := by
  rw [translated_iff hw hs h hc]
  apply forall_congr'
  intro i
  have v := branch_order (n:=w (m-i.val)) (f:=translated (m+1) i p)
    (show φ (X-C 0) ≠ 0 by simpa using hx) (show ¬ IsUnit (φ (X-C 0)) by simpa using hu)
  rw [map_zero,sub_zero] at v
  rw [← translated_scalar φ (c:R) i.val]
  exact c.isUnit.dvd_mul_left.trans v
end

section
/-! Exact truncated jet lengths of the homogeneous rows, including vanishing lengths. -/
open EPI.Incidence.Coble.ActualTail TwoWeights TwoWeights.BinaryFrame
variable {m k : ℕ} {w : ℕ → ℕ} {R : Type v} [CommRing R]
  {V : ModuleCat.{v} R} {B D : Basis Bool R V} {x : R}
variable [IsDomain R] {φ : K[X] →+* R} {c : Rˣ}

def Marked (t : EPI.Moment.Rotation.Model d n) (p : ℕ → K[X]) : Prop :=
  ∀ i, i < t.a → X^(t.q i) ∣ translated t.a i p

theorem mark_iff {y : Fin (t.r.n+1) → R} (hx : φ X ≠ 0) (hu : ¬ IsUnit (φ X))
    (h : write B t.r.n (fun j => (c:R) * φ (p j)) = write D t.r.n y)
    (hc : D.repr (B true - B false) true ∈ Ideal.span {φ X} ^ 3) :
    y ∈ flag (Ideal.span {φ X}) (weight t) t.r.n ↔ Marked t p := by
  have a := contact_three (actual_uniform_contact t.parameters)
  have hn : t.r.n+1 = t.a := by
    have u := positive t
    change t.a-1+1 = t.a
    omega
  rw [horizontal_iff (w:=weight t) (mono_order _ _ _ _) (order_step a.le _ _) hx hu h hc]
  constructor
  · intro z i hi
    have e := z ⟨i,by omega⟩
    change X^(weight t (t.r.n-i)) ∣ translated (t.r.n+1) i p at e
    rwa [hn,← exact_order i hi] at e
  · intro z i
    have hi : i.val < t.a := lt_of_lt_of_eq i.isLt hn
    rw [← exact_order i hi]
    have e := z i hi
    rwa [← hn] at e
end

section
/-! Polynomial branches themselves supply the prescribed length-three frame. -/
open EPI.Incidence.Coble.ActualTail TwoWeights TwoWeights.BinaryFrame
variable {m k : ℕ} {w : ℕ → ℕ} {R : Type v} [CommRing R]
  {V : ModuleCat.{v} R} {B D : Basis Bool R V} {x : R}

theorem Marked.atMark (h : Marked t p) :
    AtMark.{u} t.r.n p (weight t) := by
  let M := ModuleCat.of K[X] (Bool → K[X])
  let A : Basis Bool K[X] M := Pi.basisFun _ _
  obtain ⟨G,e,_⟩ := difference_basis A
  let ψ := RingHom.id K[X]
  let s := write A t.r.n (fun j => ((1 : K[X]ˣ):K[X]) * ψ (p j))
  let y := (write G t.r.n).symm s
  have hy : s = write G t.r.n y := ((write G t.r.n).apply_symm_apply s).symm
  have hu : ¬ IsUnit (ψ X) := by simpa [ψ] using not_isUnit_X_sub_C (0:K)
  have hc : G.repr (A true - A false) true ∈ Ideal.span {ψ X} ^ 3 := by rw [← e];simp
  exact ⟨K[X],inferInstance,inferInstance,ψ,M,A,G,1,y,X_ne_zero,hu,hc,hy,
    (mark_iff (c:=1) (p:=p) (t:=t) (φ:=ψ) (B:=A) X_ne_zero hu hy hc).mpr h⟩

theorem atMark_iff : AtMark.{u} t.r.n p (weight t) ↔ Marked t p :=
  ⟨fun h i hi => jet_from_flag h i hi,Marked.atMark⟩
end

end
end EPI.FastChain.EqualRay
