import BiranIIExactTransport

/-! Finite gluing in local coefficient spaces, rather than spaces of
    rational functions. The cohomological index b is still explicit. -/
namespace BiranII
noncomputable section
universe u
variable {K A : Type u} {L ι ρ : Type*} [Field K] [CharZero K]
  [CommRing A] [Algebra K A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
  [Field L] [Algebra K L] [Algebra A L] [IsScalarTower K A L] [IsFractionRing A L]
  (B : ρ → Type*) [∀ j, CommRing (B j)] [∀ j, Algebra K (B j)] [∀ j, Algebra (B j) L]
  [∀ j, IsScalarTower K (B j) L] [∀ j, IsDomain (B j)] [∀ j, IsNoetherianRing (B j)]
  [∀ j, IsIntegrallyClosed (B j)] [∀ j, IsFractionRing (B j) L] (v : ρ → L) (hv : ∀ j, v j ≠ 0)
  [Fintype ι] [Nonempty ι] (p : A →ₐ[K] K) (n : ι → ℕ) {k : ℕ}

abbrev singleCoefficients (r : ℕ) :=
  cechZero (blowupCover B v hv (fun _ : Unit => r) (fun _ => p))

def cechIndex (A : Type u) [CommRing A] [Algebra K A] [Algebra A L]
    [IsScalarTower K A L] (b : ℕ) : ℤ :=
  (Module.finrank K (cechZero (unmodifiedCover K A B v hv)) : ℤ) - b

omit [CharZero K] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    [∀ j, IsDomain (B j)] [∀ j, IsNoetherianRing (B j)]
    [∀ j, IsIntegrallyClosed (B j)] [∀ j, IsFractionRing (B j) L] in
theorem cechIndex_eq (b : ℕ) :
    cechIndex (K := K) B v hv A b = eulerIndex A (sideSections B K v) b := by
  obtain ⟨f⟩ := old_equiv K A B v hv
  rw [cechIndex,eulerIndex,f.finrank_eq]

theorem coefficient_gluing (sm : smoothLift K A) (dim : ∀ z : A →ₐ[K] K, dimensionTwo z)
    (sep : ∀ d, (∀ z : A →ₐ[K] K, z d = 0) → d = 0)
    (h : ∀ j, regularTransition (K := K) A (B j) (v j))
    (b : ℕ) (hc : critical (jetLength n) k)
    (q : ι → K × K) (hi : planeDim n q k = 0)
    (hb : Subsingleton (bubbleCokernel n q k))
    (ho : exactSpace K (singleCoefficients B v hv p k) (cechIndex (K := K) B v hv A b - tri k))
    (ho' : tri k < jetLength n → exactSpace K (singleCoefficients B v hv p (k+1))
      (cechIndex (K := K) B v hv A b - tri (k+1))) :
    principalOn (chartEval (fun z : A →ₐ[K] K => z)) (fun x : ι → A →ₐ[K] K =>
      Function.Injective x ∧ exactSpace K (cechZero (blowupCover B v hv n x))
        (cechIndex (K := K) B v hv A b - jetLength n)) := by
  simp only [cechIndex_eq,singleCoefficients] at ho ho' ⊢
  have e (r : ℕ) := blowup_equiv B v hv (fun _ : Unit => r) (fun _ => p) sm dim sep
  obtain ⟨P,hP,g⟩ := smooth_atlas_gluing B v p n sm dim sep h b hc q hi hb
    ((exact_transport_iff (e k) _).mpr ho)
    (fun a => (exact_transport_iff (e (k+1)) _).mpr (ho' a))
  refine ⟨P,hP,fun x hx => ⟨(g x hx).1,?_⟩⟩
  exact (exact_transport_iff (blowup_equiv B v hv n x sm dim sep) _).mp (g x hx).2

end
end BiranII
