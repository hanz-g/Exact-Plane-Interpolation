import EPIPaperICommonPoleTwoChains

/-! I, §7.1. The actual four branch inequalities give the marked polynomial display for both tests. -/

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
/-! I, §7.1. Only the punctured affine coefficients and their extension in the regular frames enter the upper bound. -/
open Pole
open EPI.Moment.Rotation.Wide
variable {z : Fin 3 → K} {E : ℤ} {n : ℕ} {a : Pole.Branches}
    {V : ModuleCat.{u} Γ(X,U)} {P Q : Module.Basis Bool Γ(X,U) V}
    {ψ : OpenLine z →+* Γ(X,U)} {D : Frame M U (Fin (m+1))}
    {B : Fin 3 → ℕ → ℤ} {R : ℕ → ℤ}

def coordinate (ψ : OpenLine z →+* Γ(X,U)) : Polynomial K →+* Γ(X,U) :=
  ψ.comp (algebraMap (Polynomial K) (OpenLine z))

theorem end_units (ψ : OpenLine z →+* Γ(X,U)) (j : Fin 3) :
    IsUnit (coordinate ψ (Polynomial.X-Polynomial.C (z j))) := by
  have h : IsUnit (coordinate ψ (punctures z)) :=
    (IsLocalization.Away.algebraMap_isUnit (S := OpenLine z) (punctures z)).map ψ
  rw [punctures,map_prod] at h
  exact IsUnit.prod_iff.mp h j (Finset.mem_univ j)

/-- Compare the two regular frames only on the marked open. There are
no coarse degree inequalities or gluing conditions in this definition. -/
def OnBranches (D : Frame M U (Fin (m+1))) (P Q : Module.Basis Bool Γ(X,U) V)
    (ψ : OpenLine z →+* Γ(X,U)) (n : ℕ) (a : Pole.Branches) (E : ℤ) : Prop :=
  ∀ s : Γ(M,⊤), ∃ y : ℕ → OpenLine z, Extends a E n y ∧
      write P m (fun i => ψ (y i.val)) = write Q m (inFrame D s)

theorem OnBranches.read (w : OnBranches D P Q ψ n a E) (h : Matches a n B R) :
    RationalExpansion D P Q (coordinate ψ) n z E B R := by
  have k := punctures_unit (end_units ψ)
  have q := transfer_unique k ψ (fun _ => rfl)
  intro s
  obtain ⟨y,e,c⟩ := w s
  refine ⟨fun i => rational z (y i),fun i => ψ (y i.val),h.orders e,c,?_⟩
  intro i
  have v := open_value k (y i.val)
  rw [← q] at v
  exact v
end

section
/-! I, §7.1. Pass to the marked polynomial display for either scalar degree and either numerical model. -/
open Pole
open EPI.Moment.Rotation.Wide
variable {z : Fin 3 → K} {E : ℤ} {n : ℕ} {a : Pole.Branches}
    {V : ModuleCat.{u} Γ(X,U)} {P Q : Module.Basis Bool Γ(X,U) V}
    {ψ : OpenLine z →+* Γ(X,U)} {D : Frame M U (Fin (m+1))}
    {B : Fin 3 → ℕ → ℤ} {R : ℕ → ℤ}

theorem OnBranches.homogeneous {d r : ℕ} {t : EPI.Moment.Rotation.Model d r}
    {S : EqualRay.Subdivision t} (w : OnBranches D P Q ψ t.a (longShort S) E)
    (h : m+1 = t.a) (hz : Function.Injective z) :
    ∃ c : Γ(X,U)ˣ, ∀ s : Γ(M,⊤), ∃ p, EqualRay.PoleBounds t z E p ∧
      displays D P Q (coordinate ψ) c s p :=
  (w.read (longShort_matches S)).clear h (end_units ψ) hz (first_increasing t)
    (fun _ e => e.original hz)

theorem OnBranches.varied {r : Series} {L T : ℕ} {F G : ℕ → ℕ → ℤ}
    (w : OnBranches D P Q ψ r.a (paired r.n L T F G) E)
    (a : Rounded r L T F G) (h : m+1 = r.a) (hz : Function.Injective z) :
    ∃ c : Γ(X,U)ˣ, ∀ s : Γ(M,⊤), ∃ p, FourBounds r z E p ∧
      displays D P Q (coordinate ψ) c s p :=
  (w.read (varied_matches a (by omega))).clear h (end_units ψ) hz r.increasing
    (fun _ e => e.angular hz)
end

end
end EPI.FastChain.FirstRank
