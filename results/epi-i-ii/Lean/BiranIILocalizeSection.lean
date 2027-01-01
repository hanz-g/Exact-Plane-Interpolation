import BiranIIExtendLocus
import BiranIIIdealGluing

/-! Pass a two-column gluing problem through an affine localization. -/
namespace BiranII
open Module
noncomputable section
universe u
variable {K A : Type u} {ι V : Type*} [Field K] [CommRing A]
  [Algebra K A] [AddCommGroup V] [Module K V]
  (B : Type u) [CommRing B] [Algebra K B] [Algebra A B] [IsScalarTower K A B]

def localizeSection (C : V →ₗ[K] A) : V →ₗ[K] B :=
  (Algebra.algHom K A B).toLinearMap.comp C

variable (c : A) [IsLocalization.Away c B] (C : V →ₗ[K] A)

include c in
theorem restrict_order (p : B →ₐ[K] K) (j : ℕ) :
    fatAt id (localizeSection B C) p j = fatAt id C (contractPoint A p) j := by
  ext a
  exact contracted_power c p (C a) j

include c in
theorem restrict_orders (n : ι → ℕ) (p : ι → B →ₐ[K] K) :
    fatAtMany id (localizeSection B C) n p = fatAtMany id C n (contractPoint A ∘ p) := by
  unfold fatAtMany
  exact iInf_congr fun i => restrict_order B c C (p i) (n i)

variable [CharZero K] [IsDomain A] [Fintype ι] [FiniteDimensional K V]

theorem affine_local_gluing (u : A →ₐ[K] K) (n : ι → ℕ) {k : ℕ} {χ : ℤ}
    (L : LocalCoordinates K B) (hu : u c ≠ 0)
    (h : ∀ a, (∀ z : A →ₐ[K] K, z a = 0) → a = 0)
    (hχ : χ ≤ (finrank K V : ℤ)) (hc : critical (jetLength n) k)
    (q : ι → K × K) (hi : planeDim n q k = 0) (hb : planeExact n q (k+1))
    (ho : (finrank K (fatAt id C u k) : ℤ) = max (χ - tri k) 0)
    (ho' : tri k < jetLength n →
      (finrank K (fatAt id C u (k+1)) : ℤ) = max (χ - tri (k+1)) 0) :
    principalOn (chartEval id) (fun x : ι → A →ₐ[K] K => Function.Injective x ∧
      (finrank K (fatAtMany id C n x) : ℤ) = max (χ - jetLength n) 0) := by
  obtain ⟨v,rfl⟩ := open_select B c u hu
  have hc' : c ≠ 0 := fun e => hu (by rw [e,map_zero])
  have e := open_separates B c hc' h
  obtain ⟨P,hP,g⟩ := ideal_gluing id (localizeSection B C) v n (toFrame L id e)
    e (local_span L id e) hχ hc q hi hb (by rwa [restrict_order B c]) (fun z => by
      rw [restrict_order B c]
      exact ho' z)
  apply extend_locus B c
  refine ⟨P,hP,fun x hx => ⟨(contract_injective c).comp (g x hx).1,?_⟩⟩
  rw [← restrict_orders B c]
  exact (g x hx).2
end
end BiranII
