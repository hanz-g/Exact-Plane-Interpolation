import BiranIINativeDenseHomogeneousTwistedComparison
import TauCeti.AlgebraicGeometry.Chow
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.RelativeProjective
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpectrum
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension

/-! Actual dense approximation for coherent cohomological dimension.
The projective Chow modification has the same dimension, including
reducible schemes. Its sufficiently high homogeneous twist is
acyclic for the direct image; the actual dense comparison gives a
coherent target with no cohomology past that dimension. -/
namespace BiranII.NativeProperDenseAcyclicApproximation
open AlgebraicGeometry CategoryTheory MonoidalCategory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.NativeDenseHomogeneousTwistedComparison
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]

/-- The original proper scheme and its actual modification have
equal dimension, by the same dense open subschemes. This does not
require irreducibility of either scheme. -/
theorem actual_native_proper_modification_same_dimension
    {X Y : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [IsProper p]
    (π : Y ⟶ X) [IsModification π] :
    topologicalKrullDim Y = topologicalKrullDim X := by
  let _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  let _ : IsProper (π ≫ p) := inferInstance
  let _ : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace (π ≫ p)
  obtain ⟨U,hU,hPre,hIso⟩ := IsModification.exists_isIso_morphismRestrict (f := π)
  let V := π ⁻¹ᵁ U
  have hX := topologicalKrullDim_closure_of_isLocallyClosed p U.isOpen.isLocallyClosed
  rw [dense_iff_closure_eq.mp hU] at hX
  have hXu : topologicalKrullDim U.toScheme = topologicalKrullDim X :=
    hX.symm.trans (Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq
  have hY := topologicalKrullDim_closure_of_isLocallyClosed (π ≫ p) V.isOpen.isLocallyClosed
  rw [dense_iff_closure_eq.mp hPre] at hY
  have hYv : topologicalKrullDim V.toScheme = topologicalKrullDim Y :=
    hY.symm.trans (Homeomorph.Set.univ Y).isHomeomorph.topologicalKrullDim_eq
  let _ : IsIso (π ∣_ U) := hIso
  let e : V.toScheme ≅ U.toScheme := asIso (π ∣_ U)
  exact hYv.symm.trans (e.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq.trans hXu)

/-- For every coherent module on the original proper scheme, an
actual dense comparison to a coherent module with vanishing
past the dimension is obtained from Chow's lemma and a single
sufficiently high homogeneous twist. -/
theorem actual_native_proper_dense_acyclic_approximation
    {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
    [IsProper (X ↘ Spec (CommRingCat.of k))]
    (M : X.Modules) [M.IsFinitePresentation] :
    ∃ (N : X.Modules) (_ : N.IsFinitePresentation) (f : M ⟶ N) (V : X.Opens),
      Dense (V : Set X) ∧ IsIso ((restrictFunctor V.ι).map f) ∧
      ∀ n : ℕ,topologicalKrullDim X < n → Subsingleton (Cohomology N n) := by
  let p := X ↘ Spec (CommRingCat.of k)
  let _ : IsNoetherian X := isNoetherian_of_finiteType p
  obtain ⟨Y,ovY,π,hMod,hSurj,hProj,hY⟩ := exists_projectiveModification p
  let _ : Y.Over (Spec (CommRingCat.of k)) := ovY
  let _ : IsModification π := hMod
  let _ : Surjective π := hSurj
  let _ : Y.IsProjectiveOver k := hProj
  let _ : π.IsOver (Spec (CommRingCat.of k)) := ⟨hY.symm⟩
  have hDim : topologicalKrullDim Y = topologicalKrullDim X :=
    actual_native_proper_modification_same_dimension p π
  let _ : IsNoetherian Y := isNoetherian_of_finiteType (π ≫ p)
  obtain ⟨n,i,_,_⟩ := AlgebraicGeometry.Scheme.IsProjectiveOver.exists_isClosedImmersion_pi k (X := Y)
  let W := Fin (n+2) → k
  have hi : i ≫ TauCeti.SymmetricAlgebra.projToSpec k W = π ≫ p :=
    (comp_over i (Spec (CommRingCat.of k))).trans hY
  obtain ⟨m,hm,a,V,hV,hIso⟩ :=
    actual_native_dense_homogeneous_twisted_comparison π i M
  let F := (Scheme.Modules.pullback π).obj M
  obtain ⟨m₀,hVan⟩ :=
    π.exists_isZero_higherDirectImage_tensor_pullback_twistingSheaf_of_isSeparated p i hi F
  let d := m₀.toNat
  have hd : m₀ ≤ (d : ℤ) := by dsimp [d]; omega
  have hmD : d ≤ m*d := Nat.le_mul_of_pos_left d hm
  have hTw : m₀ ≤ ((m*d : ℕ) : ℤ) := hd.trans (by exact_mod_cast hmD)
  let O := Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule k W)
    ((m*d : ℕ) : ℤ)
  let E := F ⊗ (Scheme.Modules.pullback i).obj O
  let N := (Scheme.Modules.pushforward π).obj E
  have : N.IsFinitePresentation :=
    π.isFinitePresentation_pushforward_of_projectiveEmbedding p i hi E
  refine ⟨N,inferInstance,nativeHomogeneousTwistedComparison π i M a d,V,hV,hIso d,?_⟩
  intro q hq
  have hYq : topologicalKrullDim Y < q := hDim.trans_lt hq
  exact (π.subsingleton_cohomology_pushforward_iff_of_isZeroHigherDirectImage E
    (fun j => hVan _ hTw (j+1) (Nat.succ_pos j)) q).mpr
    (subsingleton_cohomology_of_topologicalKrullDim_lt k E hYq)

end
end BiranII.NativeProperDenseAcyclicApproximation
