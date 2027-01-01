import EPIPaperICommonNefPlaneConstruction093
import TauCeti.AlgebraicGeometry.Blowup.Ample
import TauCeti.AlgebraicGeometry.Blowup.Point.Smooth
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Smooth

/-! I, 9.2. Actual marked regular point towers over a projective plane. -/

namespace EPI.Incidence.Coble.GeometricNef.Points
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame EPI.ActualNormalConnecting
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeClosedIdealLineExact
open TauCeti.AlgebraicGeometry (LineBundleClass InvertibleSheaf)
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_surjective)
open TauCeti.AlgebraicGeometry.Chow
open scoped AlgebraicGeometry
open Filter Topology
open EPI.Directional EPI.Quartet.Asymptotic BiranII
open scoped Classical
universe u
variable (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]

section
/-! I, 9.2. Recursive total transforms and smoothness of a pointed blowup. -/
open TauCeti.AlgebraicGeometry (BlowupTower)
open TauCeti.AlgebraicGeometry.BlowupTower
open TopologicalSpace AlgebraicGeometry.Scheme.IdealSheafData

/-- The divisor dH − ∑ mᵢEᵢ built by successive pullbacks.
The most recent centre has label zero. -/
def totalClass (L : LineBundleClass X) : {n : ℕ} → {Z : Scheme.{u}} →
    BlowupTower X n Z → ℤ → (Fin n → ℤ) → LineBundleClass Z
  | _, _, .nil, d, _ => L ^ d
  | _, _, .snoc T I, d, m =>
      LineBundleClass.pullback I.blowupToBase (totalClass L T d (fun i => m i.succ)) *
        I.blowupExceptionalClass ^ (-m 0)

theorem totalClass_step {n : ℕ} {Z : Scheme.{u}} (L : LineBundleClass X)
    (T : BlowupTower X n Z) (I : Z.IdealSheafData) (d : ℤ) (m : Fin (n+1) → ℤ) :
    totalClass L (T.snoc I) d m =
      LineBundleClass.pullback I.blowupToBase (totalClass L T d (fun i => m i.succ)) *
        I.blowupExceptionalClass ^ (-m 0) := rfl

theorem next_smooth [IsAlgClosed K] [SmoothOfRelativeDimension 2 (X ↘ Spec (.of K))]
    {p : X} (hp : IsClosed ({p} : Set X)) :
    SmoothOfRelativeDimension 2 ((vanishingIdeal ⟨closure {p},isClosed_closure⟩).blowupToBase ≫
      X ↘ Spec (.of K)) := by
  have := SmoothOfRelativeDimension.smooth 2 (X ↘ Spec (.of K))
  have : Etale (X.fromSpecResidueField p ≫ X ↘ Spec (.of K)) := by
    rw [← SpecMap_residueFieldIsoBase_inv (X ↘ Spec (.of K)) p hp]
    infer_instance
  rw [← Scheme.ker_fromSpecResidueField_eq_vanishingIdeal p]
  exact Scheme.Hom.smoothOfRelativeDimension_blowupToBase_comp_of_closedPoint _ hp
end

section
/-! I, 9.2. Preserve the original total transforms all the way up a tower. -/
open TauCeti.AlgebraicGeometry (BlowupTower)
open TauCeti.AlgebraicGeometry.BlowupTower
open TopologicalSpace AlgebraicGeometry.Scheme.IdealSheafData
variable {n : ℕ} {Z : Scheme.{u}} {T : BlowupTower X n Z}
variable [IsAlgClosed K] [IsIntegral X] [X.IsProjectiveOver K]
  [SmoothOfRelativeDimension 2 (X ↘ Spec (.of K))]

theorem lift_tower (L : LineBundleClass X) (U : PlaneData K (Fin 0) X)
    (hU : ∀ d m, signedClass U d m = L ^ d) (hT : IsRegularPointTower X T) :
    ∃ _ : Z.Over (Spec (.of K)), T.toBase.IsOver (Spec (.of K)) ∧
      IsIntegral Z ∧ Z.IsProjectiveOver K ∧ SmoothOfRelativeDimension 2 (Z ↘ Spec (.of K)) ∧
      ∃ W : PlaneData K (Fin n) Z, ∀ d m, signedClass W d m = totalClass L T d m := by
  induction hT with
  | nil =>
    exact ⟨inferInstance, ⟨Category.id_comp _⟩, inferInstance, inferInstance, inferInstance, U, hU⟩
  | @snoc n Y S _ p hp _ hdim ih =>
    obtain ⟨ov,ho,hi,hj,hs,V,hV⟩ := ih
    have := SmoothOfRelativeDimension.smooth 2 (Y ↘ Spec (.of K))
    have : AlgebraicGeometry.IsNoetherian Y :=
      TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (Y ↘ Spec (.of K))
    have : TauCeti.AlgebraicGeometry.IsRegular Y :=
      ⟨TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth (Y ↘ Spec (.of K))⟩
    let I := vanishingIdeal (Closeds.mk (closure {p}) isClosed_closure)
    let : I.blowup.Over (Spec (.of K)) := ⟨I.blowupToBase ≫ Y ↘ Spec (.of K)⟩
    have : I.blowupToBase.IsOver (Spec (.of K)) := ⟨rfl⟩
    have hY : IsIntegral I.blowup := isIntegral_blowup
      (support_vanishingIdeal_closure_singleton_ne_top (p:=p) (by rw [hdim]; norm_num))
    obtain ⟨W,e⟩ := extend hp hdim V
    refine ⟨inferInstance, ⟨?_⟩, hY, I.isProjectiveOver_blowup K, next_smooth K hp, W, ?_⟩
    · rw [toBase_snoc, Category.assoc, comp_over S.toBase (Spec (.of K))]
      rfl
    · intro d m
      rw [e, hV, totalClass_step]
end

section
/-! I, 9.2. Signed coordinates on every regular point tower of the projective plane. -/
open TauCeti.AlgebraicGeometry (BlowupTower)
open TauCeti.AlgebraicGeometry.BlowupTower
open TopologicalSpace AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti.SymmetricAlgebra AlgebraicGeometry.Proj
variable {V : Type u} [AddCommGroup V] [Module K V] {n : ℕ} {Z : Scheme.{u}}

/-- The hyperplane on the plane, before any blowup. -/
def line (V : Type u) [AddCommGroup V] [Module K V] :
    LineBundleClass (Proj (homogeneousSubmodule K V)) :=
  mk ⟨twistingSheaf (homogeneousSubmodule K V) 1, inferInstance⟩

theorem marked_plane [IsAlgClosed K] (hV : Module.finrank K V = 3)
    (T : BlowupTower (Proj (homogeneousSubmodule K V)) n Z)
    (hT : IsRegularPointTower _ T)
    [Z.Over (Spec (.of K))] [T.toBase.IsOver (Spec (.of K))] :
    IsIntegral Z ∧ Z.IsProjectiveOver K ∧ SmoothOfRelativeDimension 2 (Z ↘ Spec (.of K)) ∧
      ∃ W : PlaneData K (Fin n) Z, ∀ d m, signedClass W d m = totalClass (line K V) T d m := by
  have := Module.finite_of_finrank_eq_succ hV
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R:=K) (by omega)
  have : SmoothOfRelativeDimension 2 (Proj (homogeneousSubmodule K V) ↘ Spec (.of K)) := by
    change SmoothOfRelativeDimension 2 (projToSpec K V)
    simpa using smoothOfRelativeDimension_projToSpec K (Module.finBasisOfFinrankEq K V hV)
  have h (d : ℤ) (m : Fin 0 → ℤ) : signedClass (plane K hV) d m = line K V ^ d := by
    rw [Subsingleton.elim m 0, plane_twist, lineBundleClass_twistingSheaf_eq_zpow]
    rfl
  have ht := comp_over T.toBase (Spec (.of K))
  obtain ⟨⟨g⟩,⟨hg⟩,z⟩ := lift_tower K (line K V) (plane K hV) h hT
  have e : g = _ := hg.symm.trans ht
  subst g
  exact z
end

end
end EPI.Incidence.Coble.GeometricNef.Points
