import EPIPaperICommonFibreConductorExact

/-! I, §7.5. Approximate a primitive direction to arbitrary order. In the nodal scheme presentation prescribe the direction on 3P without supplying any polynomial jet representatives. -/

namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf
open TauCeti.SymmetricAlgebra (homogeneousSubmoduleMapₛₗ)
open scoped TensorProduct AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}} {U : X.Opens} {V T : X.Modules}
    {m : ℕ} (g : Y ⟶ X)


section
/-! Congruence of two coefficients in one frame implies congruence of every coordinate in another frame. -/
namespace PrescribedDirection
open Polynomial
variable {R M K : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Field K] (b w : Module.Basis Bool R M) (I : Ideal R)

theorem read (v : M) (p q : R)
    (hp : p - b.repr v false ∈ I) (hq : q - b.repr v true ∈ I) (i : Bool) :
    w.repr (p • b false + q • b true) i - w.repr v i ∈ I := by
  have s := b.sum_repr v
  rw [Fintype.sum_bool,add_comm] at s
  have h : p • b false + q • b true - v =
      (p - b.repr v false) • b false + (q - b.repr v true) • b true := by
    rw [sub_smul,sub_smul,← add_sub_add_comm,s]
  rw [← Finsupp.sub_apply,← map_sub,h,map_add,w.repr.map_smul,w.repr.map_smul,Finsupp.add_apply,
    Finsupp.smul_apply,Finsupp.smul_apply,smul_eq_mul,smul_eq_mul]
  exact I.add_mem (I.mul_mem_right _ hp) (I.mul_mem_right _ hq)

theorem primitive (proper : I ≠ ⊤) :
    b.repr (w false) false ∉ I ∨ b.repr (w false) true ∉ I := by
  by_contra! k
  have h := read b w I (w false) 0 0 (by simpa using I.neg_mem k.1)
    (by simpa using I.neg_mem k.2) false
  have : (1 : R) ∈ I := by simpa using I.neg_mem h
  exact proper (top_unique fun t _ => by simpa using I.mul_mem_left t this)

end PrescribedDirection
end

section
/-! An arbitrary primitive direction has a primitive polynomial representative modulo any positive power of the marked ideal. -/
namespace PrescribedDirection
open Polynomial
variable {R M K : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Field K] (b w : Module.Basis Bool R M) (I : Ideal R)
  (φ : Polynomial K →+* R) (x : K)

theorem eval_mem (e : φ (Polynomial.X - C x) ∈ I) {p : Polynomial K}
    (h : p.eval x = 0) : φ p ∈ I := by
  obtain ⟨q,rfl⟩ := dvd_iff_isRoot.mpr h
  rw [map_mul]
  exact I.mul_mem_right _ e

theorem representative {m : ℕ} (pos : 0 < m) (proper : I ≠ ⊤)
    (e : φ (Polynomial.X - C x) ∈ I)
    (surj : Function.Surjective ((Ideal.Quotient.mk (I^m)).comp φ)) :
    ∃ p q : Polynomial K, (p.eval x ≠ 0 ∨ q.eval x ≠ 0) ∧
      w.repr (φ p • b false + φ q • b true) true ∈ I^m := by
  have r (i : Bool) : ∃ p : Polynomial K, φ p - b.repr (w false) i ∈ I^m := by
    obtain ⟨p,hp⟩ := surj (Ideal.Quotient.mk (I^m) (b.repr (w false) i))
    exact ⟨p,Ideal.Quotient.eq.mp hp⟩
  obtain ⟨p,hp⟩ := r false
  obtain ⟨q,hq⟩ := r true
  refine ⟨p,q,?_,?_⟩
  · by_contra! k
    have h (f : Polynomial K) (z : R) (hf : f.eval x = 0) (hz : φ f - z ∈ I^m) : z ∈ I := by
      have l : φ f - z ∈ I := Ideal.pow_le_self pos.ne' hz
      simpa using I.sub_mem (eval_mem I φ x e hf) l
    exact (primitive b w I proper).elim (fun f => f (h p _ k.1 hp)) (fun f => f (h q _ k.2 hq))
  · simpa using read b w (I^m) (w false) _ _ hp hq true

end PrescribedDirection
end

section
/-! For a principal marked ideal with parameter in the chart ring, residue surjectivity suffices for approximation to all orders. -/
namespace PrescribedDirection
variable {A R : Type*} [CommRing A] [CommRing R]
    (I : Ideal R) (φ : A →+* R)

theorem jet_surjective {a : A} (gen : I = Ideal.span {φ a})
    (residue : Function.Surjective ((Ideal.Quotient.mk I).comp φ)) (n : ℕ) :
    Function.Surjective ((Ideal.Quotient.mk (I^n)).comp φ) := by
  have lift (k : ℕ) (v : R) : ∃ s : A, φ s - v ∈ I^k := by
    induction k generalizing v with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      obtain ⟨s,hs⟩ := residue (Ideal.Quotient.mk I v)
      have h : φ s - v ∈ I := Ideal.Quotient.eq.mp hs
      rw [gen,Ideal.mem_span_singleton] at h
      obtain ⟨y,hy⟩ := h
      obtain ⟨t,ht⟩ := ih y
      refine ⟨s - a * t,?_⟩
      rw [map_sub,map_mul,sub_right_comm,hy,← mul_sub,pow_succ']
      have m : φ a ∈ I := gen.symm ▸ Ideal.subset_span (Set.mem_singleton _)
      exact Ideal.mul_mem_mul m (by simpa using (I^k).neg_mem ht)
  intro v
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective v
  obtain ⟨s,hs⟩ := lift n y
  exact ⟨s,Ideal.Quotient.eq.mpr hs⟩

end PrescribedDirection
end

section
/-! Lift any direction along the marked third neighbourhood to a primitive line. Neither a polynomial jet representative nor exactness of a vector sequence is input. -/
open TauCeti.AlgebraicGeometry Presented EPI.FastChain.Interpolation Polynomial
variable {K : Type u} [Field K] {O W : Y.Opens} {Z : Scheme.{u}}
    {B : InvertibleSheaf X} {v : Γ(B.obj,U)} {b : Pair V U}
    {φ : Polynomial K →+* Γ(X,U)}
    {a : SplitChart K (lifted g B.obj) (lifted g V) O}
    {c : SplitChart K (lifted g B.obj) (lifted g V) W}
    {d e : ℕ}

theorem prescribed_conductor_line [IsAffine Z] [Nontrivial Γ(Z,⊤)] [Infinite K]
    [IsAffineHom g] (surj : Function.Surjective g) (s t : NodePair g Z)
    [IsAffineHom s.x] [IsAffineHom t.x] (sq : s.AffineEqualizer t)
    (E : FiniteLocallyFreeSheaf.FixedRank X 2) (y : E.obj.obj = V)
    (tr : a.Transition c d e) (cov : O ⊔ W = ⊤) (hd : 7 ≤ d) (he : 7 ≤ e)
    (x : Option (Fin 4) → K) (inj : Function.Injective x)
    (s₀ : s.l.Located a (x (some 0))) (s₁ : s.r.Located a (x (some 1)))
    (t₀ : t.l.Located a (x (some 2))) (t₁ : t.r.Located a (x (some 3)))
    (h : MarkChart g a v b φ)
    (w : Pair V U) (I : Ideal Γ(X,U)) (proper : I ≠ ⊤)
    (gen : I = Ideal.span {φ (Polynomial.X - C (x none))})
    (residue : Function.Surjective ((Ideal.Quotient.mk I).comp φ)) :
    ∃ j : B.obj ⟶ V, FibreNonzero (B:=B) j ∧ w.repr (j.app U v) true ∈ I^3 := by
  subst V
  obtain ⟨m,ex⟩ := s.exact_of_scalar t sq E
  have z : φ (Polynomial.X - C (x none)) ∈ I := by
    rw [gen]
    exact Ideal.subset_span (Set.mem_singleton _)
  have lift := PrescribedDirection.jet_surjective I φ gen residue 3
  obtain ⟨q,r,p,dir⟩ := PrescribedDirection.representative b w I φ (x none)
    (m:=3) (by decide) proper z lift
  exact rational_conductor_line (B:=B) g surj s t ex tr cov hd he x inj s₀ s₁ t₀ t₁
    h p w I z dir
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
