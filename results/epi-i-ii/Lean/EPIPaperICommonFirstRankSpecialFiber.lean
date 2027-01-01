import EPIPaperICommonSpecializationRegularityFromNodes
import EPIPaperICommonLineCoverRelativeBound

/-! I, §§7.1 and 7.4. The unpointed rank test on the special fibre only needs four pole bounds for each section. Both homogeneous and varied orders use the same criterion. -/

namespace EPI.FastChain.FirstRank
noncomputable section
set_option autoImplicit false
open CategoryTheory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (openAlgebra write flag nested)
open LineCover EPI.Moment
open scoped AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} {U : X.Opens}
  {M : X.Modules} {m : ℕ} {w : ℕ → ℕ}
attribute [local instance] openAlgebra

section
/-! I, §7.1. It suffices that a global section has a cleared polynomial expression on the marked chart. Vanishing can be tested there, even for a nonfree sheaf at the nodes. -/
variable {V : ModuleCat.{u} Γ(X,U)} {P Q : Module.Basis Bool Γ(X,U) V}
    {φ : Polynomial K →+* Γ(X,U)} {c : Γ(X,U)ˣ} {D : Frame M U (Fin (m+1))}

/-- The coefficients of a global section after clearing the three finite poles.
Only their restrictions to the marked open enter this equation. -/
def displays (D : Frame M U (Fin (m+1))) (P Q : Module.Basis Bool Γ(X,U) V)
    (φ : Polynomial K →+* Γ(X,U)) (c : Γ(X,U)ˣ)
    (s : Γ(M,⊤)) (p : ℕ → Polynomial K) : Prop :=
  write P m (fun i => (c:Γ(X,U)) * φ (p i.val)) = write Q m (inFrame D s)

theorem dense_read (h : Specialization.DenseDetection M U) {s t : Γ(M,⊤)}
    (e : inFrame D s = inFrame D t) : s = t := by
  have q := D.equivFun.injective e
  apply h ⊤
  let j : U ⊓ ⊤ ⟶ U := homOfLE inf_le_left
  exact (nested M s U.leTop j _).symm.trans ((congrArg (M.presheaf.map j.op) q).trans
    (nested M t U.leTop j _))

theorem displays.zero (h : Specialization.DenseDetection M U)
    {s : Γ(M,⊤)} {p : ℕ → Polynomial K}
    (x : displays D P Q φ c s p) (z : ∀ i, i < m+1 → p i = 0) : s = 0 := by
  have e : (fun i : Fin (m+1) => (c:Γ(X,U)) * φ (p i.val)) = 0 := by
    funext i
    simp [z i.val i.isLt]
  apply dense_read (D:=D) h
  apply (write Q m).injective
  unfold displays at x
  rw [← x,e,map_zero]
  have z₀ : inFrame D 0 = 0 := (congrArg D.equivFun
    (map_zero (ConcreteCategory.hom (M.presheaf.map U.leTop.op)))).trans D.equivFun.map_zero
  rw [z₀,map_zero]
end

section
/-! I, §§7.1 and 7.4. The unpointed bound uses only a single polynomial expression for each section. No descent across the ends is needed. -/
variable {V : ModuleCat.{u} Γ(X,U)} {P Q : Module.Basis Bool Γ(X,U) V}
    {φ : Polynomial K →+* Γ(X,U)} {c : Γ(X,U)ˣ} {D : Frame M U (Fin (m+1))}

/-- The numerical lower test of §7.4, in the order used on the marked curve. -/
def Lower (K : Type u) [Field K] (m : ℕ) (w : ℕ → ℕ)
    (poles : (ℕ → Polynomial K) → Prop) :=
  ∀ p, poles p → AtMark.{u} m p w → ∀ j, j < m+1 → p j = 0

theorem special_vanish [IsDomain Γ(X,U)] {poles : (ℕ → Polynomial K) → Prop}
    (h : Specialization.DenseDetection M U) (low : Lower K m w poles)
    (x : φ Polynomial.X ≠ 0) (u : ¬ IsUnit (φ Polynomial.X))
    (e : Q.repr (P true - P false) true ∈ Ideal.span {φ Polynomial.X} ^ 3)
    (expansion : ∀ s : Γ(M,⊤), ∃ p, poles p ∧ displays D P Q φ c s p)
    (s : Γ(M,⊤)) (jet : inFrame D s ∈ flag (Ideal.span {φ Polynomial.X}) w m) :
    s = 0 := by
  obtain ⟨p,a,b⟩ := expansion s
  exact b.zero h (low p a ⟨_,inferInstance,inferInstance,φ,V,P,Q,c,inFrame D s,x,u,e,b,jet⟩)
end

section
/-! I, §§7.4 and 8.4. Deduce the first test on the full polynomial space for both the fixed homogeneous powers and the angular choice. -/
open EPI.Moment.Rotation.Wide
variable {b : Fin 3 → K} {E : ℤ}

theorem lower_equal [CharZero K] {d n : ℕ} (t : EPI.Moment.Rotation.Model d n)
    (hb : Function.Injective b) (ha : ∀ i, b i ≠ 0) :
    Lower K t.r.n (EqualRay.weight t) (EqualRay.PoleBounds t b (EPI.Tail.e d n)) := by
  intro p hp mark i hi
  obtain ⟨v,e,_⟩ := (EqualRay.kernel_iff hb ha).mp ⟨hp,EqualRay.atMark_iff.mp mark⟩
  have hv : v = 0 := by
    apply Subtype.ext
    exact (t.rank ha).1 ((LinearMap.mem_ker.mp v.property).trans (map_zero _).symm)
  have w := e (EqualRay.columnIndex t ⟨i,hi⟩)
  rw [hv,map_zero] at w
  exact w.symm

theorem lower_varied (r : Series) (hb : Function.Injective b) (ha : ∀ i, b i ≠ 0)
    (mono : Monotone w) (step : ∀ i, w (i+1) ≤ w i+3)
    (q : ∀ i, i < r.a → r.q i = w (r.n-i))
    (pos : 0 < r.a) (test : Function.Injective (r.jets b E)) :
    Lower K r.n w (FourBounds r b E) := by
  intro p hp mark i hi
  obtain ⟨v,e⟩ := hp.kernel hb ha (mark.jets mono step q)
  have hv : v = 0 := by
    apply Subtype.ext
    exact test ((LinearMap.mem_ker.mp v.property).trans (map_zero _).symm)
  have w₀ := e ⟨i,by unfold Series.n at hi; omega⟩
  rw [hv,map_zero] at w₀
  exact w₀.symm
end

end
end EPI.FastChain.FirstRank
