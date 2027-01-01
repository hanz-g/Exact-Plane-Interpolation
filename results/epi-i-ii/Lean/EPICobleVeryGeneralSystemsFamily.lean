import EPICobleVeryGeneralCountablePolynomialAvoidance
import EPISharedUniversalAtSitesGenericOpenRealization

/-! A single countable exceptional family for *all* labelled plane systems.
It is independent of the point and remains valid after extending the field.
Additional countably many nonzero tests may be imposed at will. -/
noncomputable section
namespace EPI.CobleVeryGeneralSystems
open BiranII EPIShared.ActualAtSitesMatrix
open EPI.CobleVeryGeneralCountableAvoidance
set_option autoImplicit false
universe u w v

abbrev SystemIndex (ι : Type w) :=
  ((ι → ℕ) × ℕ) ⊕ {q : ι × ι // q.1 ≠ q.2}

variable {K : Type u} [Field K] {ι : Type w} [Fintype ι]

theorem marked_systems_exceptional_family (K : Type u) [Field K] (ι : Type w) [Fintype ι] :
    ∃ f : SystemIndex ι → GenericMarkRing K (ι := ι),
      (∀ j, f j ≠ 0) ∧
      ∀ (L : Type u) [Field L] (e : K →+* L) (p : ι → L × L),
        (∀ j, MvPolynomial.eval₂Hom e (components p) (f j) ≠ 0) →
        Function.Injective (fun i => (p i).1) ∧ Function.Injective p ∧
        ∀ (n : ι → ℕ) (d : ℕ),
          planeDim n p d = planeDim n (universalGenericMarks K (ι := ι)) d := by
  classical
  let g (q : (ι → ℕ) × ℕ) : GenericMarkRing K (ι := ι) :=
    Classical.choose (exists_dense_principal_open_realizing_universal_planeDim K q.1 q.2)
  let f : SystemIndex ι → GenericMarkRing K (ι := ι) :=
    Sum.elim g (fun q => MvPolynomial.X (q.val.1,true)-MvPolynomial.X (q.val.2,true))
  refine ⟨f,?_,?_⟩
  · rintro (q|q)
    · exact (Classical.choose_spec
        (exists_dense_principal_open_realizing_universal_planeDim K q.1 q.2)).1
    · intro hz
      have hX : MvPolynomial.X (q.val.1,true) =
          (MvPolynomial.X (q.val.2,true) : GenericMarkRing K (ι := ι)) := sub_eq_zero.mp hz
      exact q.property (congrArg Prod.fst (MvPolynomial.X_injective hX))
  intro L _ e p hp
  have hx : Function.Injective (fun i => (p i).1) := by
    intro i j h
    by_contra hne
    apply hp (.inr ⟨(i,j),hne⟩)
    change MvPolynomial.eval₂Hom e (components p)
      ((MvPolynomial.X (i,true) : GenericMarkRing K (ι := ι)) - MvPolynomial.X (j,true)) = 0
    rw [map_sub,MvPolynomial.eval₂Hom_X',MvPolynomial.eval₂Hom_X']
    exact sub_eq_zero.mpr h
  refine ⟨hx,fun _ _ h => hx (congrArg Prod.fst h),fun n d => ?_⟩
  exact (Classical.choose_spec
      (exists_dense_principal_open_realizing_universal_planeDim K n d)).2.2 L e p
        (hp (.inl (n,d)))

omit [Fintype ι] in
theorem dense_simultaneous_locus {J : Type v}
    (f : J → GenericMarkRing K (ι := ι)) (hf : ∀ j, f j ≠ 0) :
    Dense {x : PrimeSpectrum (GenericMarkRing K (ι := ι)) |
      ∀ j, x ∈ PrimeSpectrum.basicOpen (f j)} := by
  have h : Dense ({⊥} : Set (PrimeSpectrum (GenericMarkRing K (ι := ι)))) := by
    rw [dense_iff_closure_eq, PrimeSpectrum.closure_singleton]
    exact PrimeSpectrum.zeroLocus_bot
  apply h.mono
  rintro x (rfl : x = ⊥) j
  rw [PrimeSpectrum.mem_basicOpen]
  change f j ∉ (⊥ : Ideal (GenericMarkRing K (ι := ι)))
  simpa only [Ideal.mem_bot] using hf j

theorem avoid_additional_tests [Uncountable K]
    (f : SystemIndex ι → GenericMarkRing K (ι := ι)) (hf : ∀ j, f j ≠ 0)
    {J : Type v} [Countable J] (g : J → GenericMarkRing K (ι := ι)) (hg : ∀ j, g j ≠ 0) :
    ∃ p : ι → K × K,
      (∀ j, MvPolynomial.eval₂Hom (RingHom.id K) (components p) (f j) ≠ 0) ∧
      (∀ j, MvPolynomial.eval (components p) (g j) ≠ 0) := by
  have hn : ∀ j, Sum.elim f g j ≠ 0 := by
    rintro (i|j)
    · exact hf i
    · exact hg j
  obtain ⟨v,hv⟩ := exists_eval_ne_zero_countable (Sum.elim f g) hn
  let p : ι → K × K := fun i => (v (i,true),v (i,false))
  have hc : components p = v := by
    funext i
    rcases i with ⟨a,b⟩
    cases b <;> rfl
  refine ⟨p,?_⟩
  rw [hc]
  exact ⟨fun j => hv (.inl j),fun j => hv (.inr j)⟩

end EPI.CobleVeryGeneralSystems
