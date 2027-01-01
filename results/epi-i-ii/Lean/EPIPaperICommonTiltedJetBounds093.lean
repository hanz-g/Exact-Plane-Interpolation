import EPIPaperICommonTiltedJetChange093
import EPIPaperICommonGeometricJetCost

/-! I, Lemma 8.1. Upper semicontinuity at a direction and a uniform lower bound in the same fixed vector bundle. -/

namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
universe u v
open Module Filter

section
/-! The weighted subspace on the curve depends only on the direction modulo the cube. -/
open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open scoped TensorProduct AlgebraicGeometry
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace AffineParameters EPI.Elliptic
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
  {U : X.Opens} {V T : X.Modules} [V.IsQuasicoherent] {m : ℕ} {σ : Type}
  {I : X.IdealSheafData} {w : ℕ → ℕ}
attribute [local instance] openAlgebra globalSectionsBaseModule
namespace TiltedJet

/-- Coefficients of an actual section in an arbitrary local pair,
including pairs not arising from an extension on the whole curve. -/
def read (K : Type u) [Field K] [X.Over (Spec (.of K))]
    (h : IsAffineOpen U) (b : Pair V U) (l : LineFrame T U) (m : ℕ) :
    Γ(symPow V m ⊗ T,⊤) →ₗ[K] (Fin (m+1) → Γ(X,U)) where
  toFun s := coords h b l s
  map_add' := by intro x y; simp only [coords,map_add]
  map_smul' := by
    intro r s
    change coords _ _ _ (baseRingToGlobalSections K X r • s) = _
    rw [coords_smul]
    rfl

/-- Weighted conditions for a direction in the ratio chart. -/
def space (K : Type u) [Field K] [X.Over (Spec (.of K))]
    (h : IsAffineOpen U) (b : Pair V U) (l : LineFrame T U)
    (J : Ideal Γ(X,U)) (w : ℕ → ℕ) (m : ℕ) (r : Γ(X,U)) :
    Submodule K Γ(symPow V m ⊗ T,⊤) :=
  ((flag J w m).restrictScalars K).comap (read K h (tilt b r) l m)

theorem mem (h : IsAffineOpen U) (b : Pair V U) (l : LineFrame T U)
    (J : Ideal Γ(X,U)) (w : ℕ → ℕ) (m : ℕ) (r : Γ(X,U)) (s : Γ(symPow V m ⊗ T,⊤)) :
    s ∈ space K h b l J w m r ↔ coords h (tilt b r) l s ∈ flag J w m := Iff.rfl

theorem same (h : IsAffineOpen U) (b : Pair V U) (l : LineFrame T U)
    {J : Ideal Γ(X,U)} (d : Monotone w) (j : ∀ i, w (i+1) ≤ w i + 3)
    (m : ℕ) {r t : Γ(X,U)} (e : r-t ∈ J^3) :
    space K h b l J w m r = space K h b l J w m t := by
  ext s
  exact same_flag h l J d j (b:=tilt b r) (c:=tilt b t)
    (by rw [entry]; exact e) s
end TiltedJet
end

section
/-! Upper semicontinuity and the uniform jet cost on a fixed bundle. -/
open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open scoped TensorProduct AlgebraicGeometry
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace AffineParameters EPI.Elliptic
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
  {U : X.Opens} {V T : X.Modules} [V.IsQuasicoherent] {m : ℕ} {σ : Type}
  {I : X.IdealSheafData} {w : ℕ → ℕ}
attribute [local instance] openAlgebra globalSectionsBaseModule
namespace TiltedJet

/-- On a fixed bundle there is no transition between extension spaces.
The entries of all the tests are polynomials in the chart parameters. -/
theorem at_direction (h : IsAffineOpen U) (b : Pair V U) (l : LineFrame T U)
    {r : (σ → K) → Γ(X,U)} (hr : polynomial r) (m : ℕ) :
    family (fun t => read K h (tilt b (r t)) l m) := by
  intro s f
  apply polynomial.observe _ f
  apply polynomial.components
  intro i
  have e (t : σ → K) :
      read K h (tilt b (r t)) l m s i =
        (form Polynomial.C (1 + Polynomial.C (-r t) * Polynomial.X) Polynomial.X
          (coords h b l s)).coeff i.val := by
    apply coefficient b (r t) i
    exact (frame V h l m).injective ((reconstruct h b l s).trans
      (reconstruct h (tilt b (r t)) l s).symm)
  simp only [e]
  exact polynomial_coefficient hr _ _

/-- Weighted test dimension cannot jump up near the reference direction. -/
theorem upper [Module.Finite K Γ(symPow V m ⊗ T,⊤)]
    (h : IsAffineOpen U) (b : Pair V U) (l : LineFrame T U)
    (J : Ideal Γ(X,U)) (w : ℕ → ℕ) (a : σ → K)
    {r : (σ → K) → Γ(X,U)} (hr : polynomial r) :
    ∀ᶠ t in around a, finrank K (space K h b l J w m (r t)) ≤
      finrank K (space K h b l J w m (r a)) := by
  apply decreasing a (fun t => space K h b l J w m (r t))
  intro x hx
  exact scalar_test a _ _ ((flag J w m).restrictScalars K)
    (at_direction h b l hr m) (fun _ _ h => h) x hx

/-- The same Euler lower bound holds at every direction, without
moving the line bundle on the curve. -/
theorem cost [Module.Finite K Γ(symPow V m ⊗ T,⊤)]
    (h : IsAffineOpen U) (b : Pair V U) (l : LineFrame T U)
    {J : Ideal Γ(X,U)} (p : SimpleIdeal K J) (w : ℕ → ℕ) (r : Γ(X,U)) :
    finrank K Γ(symPow V m ⊗ T,⊤) ≤
      finrank K (space K h b l J w m r) + ∑ i : Fin (m+1), w i := by
  apply p.cost (fun i : Fin (m+1) => (LinearMap.proj i).comp (read K h (tilt b r) l m))
    (fun i => w i.val)
  exact fun _ x => x
end TiltedJet
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
