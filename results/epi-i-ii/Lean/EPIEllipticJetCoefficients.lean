import EPIEllipticFrameEmbedding
import EPIEllipticJetTable
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! Extending a finite-row Taylor map commutes with every finite jet test. No topology on the extension field. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

open PowerSeries Module LinearMap
open scoped TensorProduct Classical
variable {S : Type*} [Field S] {L : Type*} [Field L] [Algebra S L]
    {V : Type*} [AddCommGroup V] [Module S V] {n : ℕ} {m : ℕ → ℤ}

abbrev Rows (S : Type*) [Field S] (n : ℕ) := Fin (n+1) → PowerSeries S

def readJet (m : ℕ → ℤ) (F : V →ₗ[S] Rows S n) : V →ₗ[S] (Index n m → S) :=
  LinearMap.pi fun y => (coeff y.2.val).comp ((LinearMap.proj y.1).comp F)

theorem readJet_eq (m : ℕ → ℤ) (F : V →ₗ[S] Rows S n) (x : V) (y : Index n m) :
    readJet m F x y = coeff y.2.val (F x y.1) := rfl

theorem mem_readJet (m : ℕ → ℤ) (F : V →ₗ[S] Rows S n) (x : V) :
    x ∈ ker (readJet m F) ↔ ∀ j : Fin (n+1), ∀ k : ℕ, (k:ℤ) < m j →
      coeff k (F x j) = 0 := by
  rw [mem_ker]
  constructor
  · intro e j k t
    exact congrFun e ⟨j,⟨k,Int.lt_toNat.mpr t⟩⟩
  intro e
  funext y
  exact e _ _ (Int.lt_toNat.mp y.2.isLt)

def extendRows (L : Type*) [Field L] [Algebra S L] (F : V →ₗ[S] Rows S n) :
    (L ⊗[S] V) →ₗ[L] Rows L n :=
  LinearMap.pi fun i => LinearMap.liftBaseChange L
    ((PowerSeries.mapAlgHom (Algebra.ofId S L)).toLinearMap.comp ((LinearMap.proj i).comp F))

theorem extendRows_tmul (F : V →ₗ[S] Rows S n) (a : L) (x : V) (i : Fin (n+1)) :
    extendRows L F (a ⊗ₜ[S] x) i = a • PowerSeries.map (algebraMap S L) (F x i) := by
  rw [extendRows,LinearMap.pi_apply,LinearMap.liftBaseChange_tmul]
  rfl

end
end EPI.Elliptic
