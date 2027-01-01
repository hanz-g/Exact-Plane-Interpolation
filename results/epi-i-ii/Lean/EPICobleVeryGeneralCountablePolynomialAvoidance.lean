import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Set.Countable
import Mathlib.Data.Fintype.EquivFin

/-! Paper I : a countable collection of nonzero conditions in finitely many marked affine
variables is avoided simultaneously over an uncountable field. Induct on actual variables, first
make each leading coefficient nonzero, then avoid the countably many finite univariate root
sets. No complex analytic or polynomial funext dependency. -/
noncomputable section
namespace EPI.CobleVeryGeneralCountableAvoidance
open MvPolynomial
set_option autoImplicit false
universe u v w
variable {K : Type u} [Field K]

private theorem eval_finSucc_specialized {n : ℕ} (x : Fin n → K) (a : K)
    (p : MvPolynomial (Fin (n+1)) K) :
    ((MvPolynomial.finSuccEquiv K n p).map (MvPolynomial.eval x)).eval a =
      MvPolynomial.eval (Fin.cases a x) p := by
  let φ : Polynomial (MvPolynomial (Fin n) K) →+* K :=
    Polynomial.eval₂RingHom (MvPolynomial.eval x) a
  rw [Polynomial.eval_map, MvPolynomial.finSuccEquiv_apply]
  change φ (MvPolynomial.eval₂Hom
    (Polynomial.C.comp (MvPolynomial.C : K →+* MvPolynomial (Fin n) K))
    (fun i : Fin (n+1) => Fin.cases Polynomial.X
      (fun j => Polynomial.C (MvPolynomial.X j)) i) p) = _
  rw [MvPolynomial.map_eval₂Hom]
  have hc : φ.comp (Polynomial.C.comp
      (MvPolynomial.C : K →+* MvPolynomial (Fin n) K)) = RingHom.id K := by
    apply RingHom.ext
    intro c
    simp [φ, RingHom.comp_apply]
  have hv : (fun i : Fin (n+1) => φ (Fin.cases Polynomial.X
      (fun j => Polynomial.C (MvPolynomial.X j)) i)) = Fin.cases a x := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [φ]
  rw [hc,hv]; rfl

variable [Uncountable K] {β : Type v} [Countable β]

theorem exists_eval_ne_zero_countable_fin :
    ∀ (n : ℕ) (f : β → MvPolynomial (Fin n) K), (∀ i, f i ≠ 0) →
      ∃ x : Fin n → K, ∀ i, MvPolynomial.eval x (f i) ≠ 0 := by
  classical
  intro n
  induction n with
  | zero =>
    intro f hf
    refine ⟨0,fun i hz => hf i ?_⟩
    apply (MvPolynomial.isEmptyRingEquiv K (Fin 0)).injective
    rw [map_zero,MvPolynomial.isEmptyRingEquiv_eq_coeff_zero]
    rw [MvPolynomial.eval_zero] at hz
    exact hz
  | succ n ih =>
    intro f hf
    let P (i : β) := MvPolynomial.finSuccEquiv K n (f i)
    have hP (i : β) : P i ≠ 0 := by
      intro hz
      apply hf i
      apply (MvPolynomial.finSuccEquiv K n).injective
      simpa only [P,map_zero] using hz
    let g (i : β) := (P i).leadingCoeff
    have hg (i : β) : g i ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (hP i)
    obtain ⟨x,hx⟩ := ih g hg
    let Q (i : β) := (P i).map (MvPolynomial.eval x)
    have hQ (i : β) : Q i ≠ 0 := by
      intro hz
      have hc := congrArg (fun q : Polynomial K => q.coeff (P i).natDegree) hz
      apply hx i
      simpa only [Q,g,Polynomial.coeff_map,Polynomial.coeff_natDegree,Polynomial.coeff_zero] using hc
    let bad : Set K := ⋃ i : β, {a | Polynomial.IsRoot (Q i) a}
    have hbad : bad.Countable :=
      Set.countable_iUnion (fun i => (Polynomial.finite_setOfPred_isRoot (hQ i)).countable)
    have hgood : ∃ a : K, a ∉ bad := by
      by_contra h
      have hu : bad = Set.univ := Set.eq_univ_of_forall (fun a => by
        by_contra hn
        exact h ⟨a,hn⟩)
      exact Set.not_countable_univ (hu ▸ hbad)
    obtain ⟨a,ha⟩ := hgood
    refine ⟨Fin.cases a x,fun i hz => ha ?_⟩
    refine Set.mem_iUnion.mpr ⟨i,?_⟩
    change (Q i).eval a=0
    change ((MvPolynomial.finSuccEquiv K n (f i)).map (MvPolynomial.eval x)).eval a=0
    rw [eval_finSucc_specialized]
    exact hz

/-- Any finite labelled variable set, and any countable collection
    of its nonzero polynomials. The very general point is one tuple
    for the whole collection. -/
theorem exists_eval_ne_zero_countable
    {σ : Type w} [Fintype σ] (f : β → MvPolynomial σ K)
    (hf : ∀ i, f i ≠ 0) : ∃ x : σ → K, ∀ i, MvPolynomial.eval x (f i) ≠ 0 := by
  classical
  let e := Fintype.equivFin σ
  let g (i : β) := (MvPolynomial.renameEquiv K e) (f i)
  have hg (i : β) : g i ≠ 0 := by
    intro hz
    apply hf i
    apply (MvPolynomial.renameEquiv K e).injective
    simpa only [g,map_zero] using hz
  obtain ⟨x,hx⟩ := exists_eval_ne_zero_countable_fin (Fintype.card σ) g hg
  refine ⟨x ∘ e,?_⟩
  intro i
  simpa only [g,MvPolynomial.renameEquiv_apply,MvPolynomial.eval_rename] using hx i

end EPI.CobleVeryGeneralCountableAvoidance
