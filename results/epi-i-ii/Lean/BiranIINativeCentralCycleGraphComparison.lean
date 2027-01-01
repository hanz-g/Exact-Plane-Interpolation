import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Extension.FiniteType
import TauCeti.AlgebraicGeometry.Modules.PseudoCoherent.Noetherian
import TauCeti.AlgebraicGeometry.Modules.Biprod
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-! Original central curve rank-to-degree comparison. Extend the
actual graph of an isomorphism on an open to a finite-type coherent
submodule of the common biproduct. No ample line or projectivity. -/
namespace BiranII.NativeCentralCycleGraphComparison
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

/-- Two actual coherent modules isomorphic on an open admit a
common coherent comparison whose two actual projections restrict
to isomorphisms on the same open. -/
theorem actual_native_central_cycle_common_graph_comparison
    {X : Scheme.{u}} [IsNoetherian X]
    (M N : X.Modules) [M.IsFinitePresentation] [N.IsFinitePresentation]
    (U : X.Opens) (e : M.restrict U.ι ≅ N.restrict U.ι) :
    ∃ (G : X.Modules) (_ : G.IsFinitePresentation)
      (p : G ⟶ M) (q : G ⟶ N),
      IsIso ((restrictFunctor U.ι).map p) ∧ IsIso ((restrictFunctor U.ι).map q) := by
  let _ : CompactSpace X := inferInstance
  let _ : QuasiSeparatedSpace X := inferInstance
  let _ : CompactSpace U.toScheme :=
    isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact (U : Set X))
  let _ : QuasiCompact U.ι := (quasiCompact_iff_compactSpace U.ι).mpr inferInstance
  let F := restrictFunctor U.ι
  let _ : F.Additive := Scheme.Modules.restrictFunctorAdditive U.ι
  let _ : PreservesFiniteBiproducts F := Functor.preservesFiniteBiproductsOfAdditive F
  let _ : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBiproducts F
  let b := F.mapBiprod M N
  have hb : b.hom = biprod.lift (F.map (biprod.fst : M ⊞ N ⟶ M))
      (F.map (biprod.snd : M ⊞ N ⟶ N)) := Functor.mapBiprod_hom F M N
  let g : F.obj M ⟶ F.obj (M ⊞ N) :=
    biprod.lift (𝟙 (F.obj M)) e.hom ≫ b.inv
  have h₁ : b.hom ≫ biprod.fst = F.map (biprod.fst : M ⊞ N ⟶ M) := by
    rw [hb,biprod.lift_fst]
  have h₂ : b.hom ≫ biprod.snd = F.map (biprod.snd : M ⊞ N ⟶ N) := by
    rw [hb,biprod.lift_snd]
  have hg₁ : g ≫ F.map (biprod.fst : M ⊞ N ⟶ M) = 𝟙 (F.obj M) := by
    rw [← h₁]
    simp only [g,Category.assoc,Iso.inv_hom_id_assoc]
    exact biprod.lift_fst (𝟙 (F.obj M)) (show F.obj M ⟶ F.obj N from e.hom)
  have hg₂ : g ≫ F.map (biprod.snd : M ⊞ N ⟶ N) = e.hom := by
    rw [← h₂]
    simp only [g,Category.assoc,Iso.inv_hom_id_assoc,biprod.lift_snd]
  let _ : Mono g := ⟨fun {Z} a a' h => by
    have hh := congrArg (fun z : Z ⟶ F.obj (M ⊞ N) =>
      z ≫ F.map (biprod.fst : M ⊞ N ⟶ M)) h
    simpa only [Category.assoc,hg₁,Category.comp_id] using hh⟩
  obtain ⟨G,hG,hFt,j,_,eG,hj⟩ :=
    exists_isFiniteType_mono_restrict_iso U.ι g
  let _ : G.IsQuasicoherent := hG
  let _ : G.IsFiniteType := hFt
  let _ : G.IsFinitePresentation := (isPseudoCoherent_of_isLocallyNoetherian G).isFinitePresentation
  let p : G ⟶ M := j ≫ biprod.fst
  let q : G ⟶ N := j ≫ biprod.snd
  have hp : F.map p = eG.hom := by
    change F.map (j ≫ biprod.fst) = _
    rw [CategoryTheory.Functor.map_comp,hj,Category.assoc,hg₁,Category.comp_id]
  have hq : F.map q = eG.hom ≫ e.hom := by
    change F.map (j ≫ biprod.snd) = _
    rw [CategoryTheory.Functor.map_comp,hj,Category.assoc,hg₂]
  refine ⟨G,inferInstance,p,q,?_,?_⟩
  · change IsIso (F.map p)
    rw [hp]
    infer_instance
  · change IsIso (F.map q)
    rw [hq]
    infer_instance

end
end BiranII.NativeCentralCycleGraphComparison
