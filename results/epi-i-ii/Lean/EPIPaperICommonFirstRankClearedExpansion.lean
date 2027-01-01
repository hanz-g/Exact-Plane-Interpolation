import EPIPaperICommonPoleCommonUnit

/-! I, §7.1. From actual rational coefficients on the marked chart to a polynomial expansion for the first rank test. -/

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
/-! I, §§7.1–7.4. Pass from the rational coefficients of the section itself to its marked polynomial columns. The unit is fixed on the whole system. -/
open Pole
variable {z : Fin 3 → K} {E : ℤ} {n : ℕ}
    {V : ModuleCat.{u} Γ(X,U)} {P Q : Module.Basis Bool Γ(X,U) V}
    {φ : Polynomial K →+* Γ(X,U)} {D : Frame M U (Fin (m+1))}
    {B : Fin 3 → ℕ → ℤ} {R : ℕ → ℤ}

def RationalExpansion (D : Frame M U (Fin (m+1))) (P Q : Module.Basis Bool Γ(X,U) V)
    (φ : Polynomial K →+* Γ(X,U)) (n : ℕ) (z : Fin 3 → K) (E : ℤ)
    (B : Fin 3 → ℕ → ℤ) (R : ℕ → ℤ) : Prop :=
  ∀ s : Γ(M,⊤), ∃ (f : ℕ → RatFunc K) (y : Fin (m+1) → Γ(X,U)),
    Orders n z E B R f ∧ write P m y = write Q m (inFrame D s) ∧
      ∀ i, Value φ (f i.val) (y i)

theorem RationalExpansion.clear
    (a : RationalExpansion D P Q φ n z E B R) (hn : m+1 = n)
    (hz : ∀ j, IsUnit (φ (Polynomial.X-Polynomial.C (z j))))
    (hb : Function.Injective z) (inc : ∀ j i k, i ≤ k → k < n → B j i ≤ B j k)
    {poles : (ℕ → Polynomial K) → Prop}
    (u : ∀ f, Orders n z E B R f → poles (columns z B n f)) :
    ∃ c : Γ(X,U)ˣ, ∀ s : Γ(M,⊤), ∃ p, poles p ∧ displays D P Q φ c s p := by
  obtain ⟨c,w⟩ := common_unit hz hb inc
  refine ⟨c,?_⟩
  intro s
  obtain ⟨f,y,l,t,v⟩ := a s
  refine ⟨columns z B n f,u f l,?_⟩
  unfold displays
  rw [← t]
  apply congrArg (write P m)
  funext i
  exact (w E R f l i.val (hn ▸ i.isLt) _ (v i)).symm
end

end
end EPI.FastChain.FirstRank
