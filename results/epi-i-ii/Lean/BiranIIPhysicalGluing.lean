import BiranIIPhysicalEquiv
import BiranIICechGluing
import BiranIIAffineMany
import BiranIIBubbleDifference

/-! Both inner and outer hypotheses refer to explicit Čech spaces.
    No separate Euler index or rank hypothesis is supplied. -/
namespace BiranII
open Module
noncomputable section
universe u
variable {K A : Type u} {L ι ρ : Type*} [Field K] [CharZero K]
  [CommRing A] [Algebra K A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
  [Field L] [Algebra K L] [Algebra A L] [IsScalarTower K A L] [IsFractionRing A L]
  (B : ρ → Type u) [∀ j, CommRing (B j)] [∀ j, Algebra K (B j)] [∀ j, Algebra (B j) L]
  [∀ j, IsScalarTower K (B j) L] [∀ j, Algebra.FiniteType K (B j)] (v : ρ → L) (hv : ∀ j, v j ≠ 0)
  [Fintype ι] [Uncountable K] [IsAlgClosed K] [Algebra.FiniteType K A] (p : A →ₐ[K] K) (n : ι → ℕ) {k : ℕ}

theorem physical_gluing
    (M : Type*) [Field M] [Algebra K M] [Algebra (planeRing K) M]
    [IsScalarTower K (planeRing K) M] [IsFractionRing (planeRing K) M] (sm : smoothLift K A) (dim : ∀ z : A →ₐ[K] K, dimensionTwo z)
    (t : framesCompatible (unmodifiedCover K A B v hv) (oldStalks K A B L))
    (h₂ : Subsingleton (cechHTwo (unmodifiedCover K A B v hv) (oldStalks K A B L)))
    (hc : critical (jetLength n) k)
    (hn : ∃ i, 0 < n i) (q : ι → K × K) (hq : Function.Injective q)
    (hi : finrank K (bubbleGlobal M n q (k-1)) = 0)
    (hb : Subsingleton (bubbleFirst M n q k))
    (ho : exactSpace K (physicalCentre B v hv p k) (cechEuler (unmodifiedCover K A B v hv) (oldStalks K A B L) - tri k))
    (ho' : tri k < jetLength n → exactSpace K (physicalCentre B v hv p (k+1))
      (cechEuler (unmodifiedCover K A B v hv) (oldStalks K A B L) - tri (k+1))) :
    principalOn (chartEval (fun z : A →ₐ[K] K => z)) (fun x : ι → A →ₐ[K] K =>
      Function.Injective x ∧ exactSpace K (cechZero (physicalChart B v hv n x))
        (cechEuler (unmodifiedCover K A B v hv) (oldStalks K A B L) - jetLength n)) := by
  let _ : Nonempty ι := ⟨hn.choose⟩
  have eq : cechEuler (unmodifiedCover K A B v hv) (oldStalks K A B L) =
      eulerIndex A (sideSections B K v) (finrank K (cechHOne (unmodifiedCover K A B v hv) (oldStalks K A B L))) := by
    obtain ⟨f⟩ := old_equiv K A B v hv
    rw [cech_index _ _ h₂,eulerIndex,f.finrank_eq]
  rw [eq] at ho ho' ⊢
  have e (r : ℕ) := physical_equiv B v hv (fun _ : Unit => r) (fun _ => p)
    (fun _ _ _ => Subsingleton.elim _ _) sm dim t
  obtain ⟨P,hP,g⟩ := smooth_gluing (sideSections B K v) affine_separates sm dim p n
    (finrank K (cechHOne (unmodifiedCover K A B v hv) (oldStalks K A B L))) hc q
    (bubble_low M n q hn hc hi) ((bubble_first M n q k hq).mp hb)
    ((exact_transport_iff (e k) _).mpr ho)
    (fun a => (exact_transport_iff (e (k+1)) _).mpr (ho' a))
  refine ⟨P,hP,fun x hx => ⟨(g x hx).1,?_⟩⟩
  exact (exact_transport_iff (physical_equiv B v hv n x (g x hx).1 sm dim t) _).mp (g x hx).2

end
end BiranII
