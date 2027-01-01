import EPIPaperICommonChainJetSpecialization
import EPIMixedTwoInputs

/-! Two generic jet bounds for the actual powers, conditional on geometric restriction data. -/

namespace EPI.FastChain
noncomputable section
set_option autoImplicit false
open Finset
variable {m n k r : ℕ} {a b t : ℤ} {c d e : ℕ → ℤ}

section
/-! Generic sections can be read in any family with the prescribed central restrictions. No lifting of special sections is used. -/
open Module
open scoped TensorProduct
universe u v
variable {R k F : Type u} [CommRing R] [Field k] [Field F]
  [Algebra R F] {ρ : R →+* k} {π : R}
  {G : Type v} [AddCommGroup G] [Module F G]
  {W Z : Type u} [AddCommGroup W] [Module k W] [AddCommGroup Z] [Module k Z]

structure Family (ρ : R →+* k) (π : R) (F : Type u) [Field F] [Algebra R F]
    (G : Type v) [AddCommGroup G] [Module F G] (j : W →ₗ[k] Z) where
  V : Type u
  U : Type u
  ι : Type u
  [addV : AddCommGroup V]
  [modV : Module R V]
  [addU : AddCommGroup U]
  [modU : Module R U]
  [finV : Module.Finite R V]
  [tfV : IsTorsionFree R V]
  [tfU : IsTorsionFree R U]
  deck : V →ₗ[R] V
  jets : V →ₗ[R] U
  central : V →ₛₗ[ρ] W
  pieces : Components π deck central ι
  compatible : ∀ v, deck v = v → jets v = 0 → j (central v) = 0
  read : G →ₗ[F] LinearMap.ker ((constraints deck jets).baseChange F)
  faithful : Function.Injective read

attribute [local instance] Family.addV Family.addU Family.modV Family.modU Family.finV
  Family.tfV Family.tfU

theorem Family.bound [IsDomain R] [IsPrincipalIdealRing R] [Flat R F]
    {j : W →ₗ[k] Z} [Module.Finite k (LinearMap.ker j)]
    (H : Family ρ π F G j) (hρ : Function.Surjective ρ) (hπ : π ≠ 0) (hp : ρ π = 0) :
    finrank F G ≤ finrank k (LinearMap.ker j) :=
  (LinearMap.finrank_le_finrank_of_injective H.faithful).trans
    (H.pieces.specialize F H.jets j hρ hπ hp H.compatible)
end

section
/-! The lower test vanishes and the upper one leaves exactly the required room on the generic side. -/
open Module
open scoped TensorProduct
universe u v
variable {R k F : Type u} [CommRing R] [Field k] [Field F]
  [Algebra R F] {ρ : R →+* k} {π : R}
  {G : Type v} [AddCommGroup G] [Module F G]
  {W Z : Type u} [AddCommGroup W] [Module k W] [AddCommGroup Z] [Module k Z]

variable [IsDomain R] [IsPrincipalIdealRing R] [Flat R F] {j : W →ₗ[k] Z}
  [Module.Finite k (LinearMap.ker j)]

theorem Family.vanish (H : Family ρ π F G j)
    (hρ : Function.Surjective ρ) (hπ : π ≠ 0) (hp : ρ π = 0)
    (h : Function.Injective j) : finrank F G = 0 := by
  have hv := H.bound hρ hπ hp
  rw [LinearMap.ker_eq_bot.mpr h,finrank_bot] at hv
  exact Nat.eq_zero_of_le_zero hv

theorem Family.room (H : Family ρ π F G j)
    (hρ : Function.Surjective ρ) (hπ : π ≠ 0) (hp : ρ π = 0)
    (ht : 0 ≤ b) (h : (finrank k (LinearMap.ker j):ℤ) = a-b) :
    finrank F G + b.toNat ≤ a.toNat := by
  have hv := H.bound hρ hπ hp
  omega
end

section
/-! For the original labeling the exact available room is obtained for the full fast window. -/
open Module
open scoped TensorProduct
universe u v
variable {R k F : Type u} [CommRing R] [Field k] [Field F]
  [Algebra R F] {ρ : R →+* k} {π : R}
  {G : Type v} [AddCommGroup G] [Module F G]
  {W Z : Type u} [AddCommGroup W] [Module k W] [AddCommGroup Z] [Module k Z]

open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Coble.TwoWeights
open EPI.Incidence.Coble.TwoWeights.Applications
open EPI.Mixed EPI.Elliptic SmoothingWithArcs Cusp FastCurve
open EPI.Moment EPI.Moment.Rotation EPI.Moment.Rotation.Wide Module
variable {D : Coble.Div} {T : Powers} {z : ℚ} {σ : Equiv.Perm Ten}

theorem placed (h : FastData D T z) : ChainTest.{u} D T z Slots.positions :=
  tested_chains (tested h.contact h.even h.window _) (placed_loops h.marks).2.1

theorem on_generic [IsDomain R] [IsPrincipalIdealRing R] [Flat R F] [CharZero k]
    (hρ : Function.Surjective ρ) (hπ : π ≠ 0) (hp : ρ π = 0)
    (h : FastData D T z) (y : ChainTest.{u} D T z σ) :
    ∃ (w : Wide.Window (slotProblem D T z σ) 0.84)
      (c : Placement w (fourth D σ)) (μ : ℤ) (l s : ℚ), Lift μ ∧
      0 < l ∧ l < 1 ∧ 0 < s ∧ s < 1 ∧
      Realized (slotProblem D T z σ) ((oldClass D).2 ∘ σ) μ
        (c.series μ).P (c.series μ).R l s ∧
      (∀ i, i < T.a.toNat → (c.series μ).q i =
        order z.den z.num.toNat T.a.toNat T.b.toNat (T.a.toNat-1-i)) ∧
      ∀ (x : Fin 3 → k), (∀ i, x i ≠ 0) →
        ∀ (S : Type v) [AddCommGroup S] [Module F S],
          (Family ρ π F S ((c.series μ).jets x (pair D fast)) → finrank F S = 0) ∧
          (Family ρ π F S ((c.series μ).jets x (pair D fast+1)) →
            finrank F S + (fastNeed D T z).toNat ≤ T.a.toNat) := by
  obtain ⟨w,c,μ,l,s,u₀,hl,hl',hs,hs',hr,hq,hj⟩ := y
  refine ⟨w,c,μ,l,s,u₀,hl,hl',hs,hs',hr,hq,?_⟩
  intro x hx S _ _
  obtain ⟨a,_,b⟩ := hj k x hx
  exact ⟨fun A => A.vanish hρ hπ hp a,fun B => B.room hρ hπ hp h.loss.1 b⟩
end

end
end EPI.FastChain
