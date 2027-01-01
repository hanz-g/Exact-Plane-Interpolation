import EPINativeGenericAffineMember
import EPINativeGenericAbsoluteFactorOrbit
import EPINativeCartierRationalSectionBasis

/-! A genuine primitive basis of the original native Cartier moving
system has a nonconstant member when its dimension exceeds one.
Permuting the actual section basis and the same primitive polynomial
roster together preserves every literal scaled rational readback;
the new distinguished coefficient is nonconstant. The actual
two-variable generic member and its actual finite Galois absolute
factor orbit follow on that exact same native basis. -/
namespace EPI.NativePrimitiveMovingGenericOrbit
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry Scheme.CartierDivisor
open AlgebraicGeometry.Scheme.Modules
open EPI.NativeCartierRationalSectionBasis
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u
private abbrev B (k : Type u) [Field k] := MvPolynomial (Fin 2) k
private abbrev K (k : Type u) [Field k] (n : ℕ) := FractionRing (MvPolynomial (Fin n) k)

theorem actual_native_primitive_moving_generic_orbit
    (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}} [IsIntegral X]
    [X.Over (Spec (CommRingCat.of k))] [Nonempty (⊤ : X.Opens)]
    (D : Scheme.CartierDivisor X) {n : ℕ} (hn : 0 < n)
    (b : Module.Basis (Fin (n+1)) k Γ(D.sheaf,⊤))
    (scale : X.functionFieldˣ) (e : X.functionField ≃ₐ[k] FractionRing (B k))
    (c : Fin (n+1) → B k) (hInd : LinearIndependent k c)
    (hPrim : ∀ f : B k, (∀ i, f ∣ c i) → IsUnit f)
    (hRead : ∀ i, (scale : X.functionField) * nativeCartierRationalRead k D (b i) =
      e.symm (algebraMap (B k) (FractionRing (B k)) (c i))) :
    ∃ (ε : Fin (n+1) ≃ Fin (n+1))
        (b' : Module.Basis (Fin (n+1)) k Γ(D.sheaf,⊤)) (c' : Fin (n+1) → B k),
      (∀ i, b' i = b (ε i)) ∧ (∀ i, c' i = c (ε i)) ∧
      (∀ i, (scale : X.functionField) * nativeCartierRationalRead k D (b' i) =
        e.symm (algebraMap (B k) (FractionRing (B k)) (c' i))) ∧
      LinearIndependent k c' ∧ (∀ f : B k, (∀ i, f ∣ c' i) → IsUnit f) ∧
      0 < (c' 0).totalDegree ∧
      let G : B (K k n) := MvPolynomial.map (algebraMap k (K k n)) (c' 0) +
        ∑ i : Fin n, MvPolynomial.C
          (algebraMap (MvPolynomial (Fin n) k) (K k n) (MvPolynomial.X i)) *
            MvPolynomial.map (algebraMap k (K k n)) (c' i.succ)
      Irreducible G ∧
      ∃ E : FiniteGaloisIntermediateField (K k n) (AlgebraicClosure (K k n)),
        ∃ (w : B E) (S : Finset (B E)),
          S.Nonempty ∧
          (∀ q, q ∈ S ↔ ∃ σ : E ≃ₐ[K k n] E, MvPolynomial.map σ.toAlgHom.toRingHom w = q) ∧
          (∀ q ∈ S, Irreducible q ∧
            EPI.NativeGenericMovingMember.coefficientNormalize q = q ∧
            Irreducible (MvPolynomial.map (algebraMap E (AlgebraicClosure (K k n))) q)) ∧
          (∀ q ∈ S, ∀ s ∈ S,
            Associated (MvPolynomial.map (algebraMap E (AlgebraicClosure (K k n))) q)
              (MvPolynomial.map (algebraMap E (AlgebraicClosure (K k n))) s) → q = s) ∧
          Associated (MvPolynomial.map (algebraMap (K k n) E) G) (∏ q ∈ S, q) ∧
          Associated (MvPolynomial.map (algebraMap (K k n) (AlgebraicClosure (K k n))) G)
            (∏ q ∈ S, MvPolynomial.map (algebraMap E (AlgebraicClosure (K k n))) q) := by
  classical
  have hPos : ∃ j : Fin (n+1), 0 < (c j).totalDegree := by
    by_contra! h
    let j : Fin (n+1) := ⟨1,by omega⟩
    let a₀ : k := (c 0).coeff 0
    let a₁ : k := (c j).coeff 0
    have h₀ : c 0 = MvPolynomial.C a₀ :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero (h 0))
    have h₁ : c j = MvPolynomial.C a₁ :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero (h j))
    have ha₁ : a₁ ≠ 0 := by
      intro ha
      apply hInd.ne_zero j
      rw [h₁,ha,map_zero]
    have hEq : a₁ • c 0 = a₀ • c j := by
      simp only [h₀,h₁,MvPolynomial.smul_eq_C_mul,← map_mul]
      exact congrArg (fun a : k => (MvPolynomial.C a : B k)) (mul_comm a₁ a₀)
    have hNe : (0 : Fin (n+1)) ≠ j := by
      intro he
      have hh := congrArg Fin.val he
      simp [j] at hh
    exact hNe (hInd.eq_of_smul_apply_eq_smul_apply a₁ a₀ 0 j ha₁ hEq)
  obtain ⟨j,hj⟩ := hPos
  let ε : Fin (n+1) ≃ Fin (n+1) := Equiv.swap 0 j
  let b' := b.reindex ε.symm
  let c' : Fin (n+1) → B k := c ∘ ε
  have hB (i : Fin (n+1)) : b' i = b (ε i) := by
    change (b.reindex ε.symm) i = _
    rw [Module.Basis.reindex_apply,Equiv.symm_symm]
  have hC (i : Fin (n+1)) : c' i = c (ε i) := rfl
  have hRead' (i : Fin (n+1)) :
      (scale : X.functionField) * nativeCartierRationalRead k D (b' i) =
      e.symm (algebraMap (B k) (FractionRing (B k)) (c' i)) := by
    rw [hB i,hC i]
    exact hRead (ε i)
  have hInd' : LinearIndependent k c' := hInd.comp ε ε.injective
  have hPrim' (f : B k) (hf : ∀ i, f ∣ c' i) : IsUnit f := by
    apply hPrim f
    intro i
    obtain ⟨l,rfl⟩ := ε.surjective i
    exact hf l
  have hDeg : 0 < (c' 0).totalDegree := by
    change 0 < (c (Equiv.swap 0 j 0)).totalDegree
    rw [Equiv.swap_apply_left]
    exact hj
  have hTail : ∃ i : Fin n, c' i.succ ≠ 0 :=
    ⟨⟨0,hn⟩,hInd'.ne_zero _⟩
  have hPrimSplit (f : B k) (hf₀ : f ∣ c' 0) (hft : ∀ i : Fin n, f ∣ c' i.succ) : IsUnit f :=
    hPrim' f (fun i => Fin.cases (motive := fun l => f ∣ c' l) hf₀ hft i)
  let G : B (K k n) := MvPolynomial.map (algebraMap k (K k n)) (c' 0) +
    ∑ i : Fin n, MvPolynomial.C
      (algebraMap (MvPolynomial (Fin n) k) (K k n) (MvPolynomial.X i)) *
        MvPolynomial.map (algebraMap k (K k n)) (c' i.succ)
  have hG : Irreducible G :=
    NativeGenericAffineMember.actual_generic_affine_member_fraction_irreducible k 2 n
      (c' 0) (fun i => c' i.succ) hDeg hTail hPrimSplit
  exact ⟨ε,b',c',hB,hC,hRead',hInd',hPrim',hDeg,hG,
    NativeGenericAbsoluteFactorOrbit.actual_generic_absolute_factor_orbit G hG⟩

end
end EPI.NativePrimitiveMovingGenericOrbit
