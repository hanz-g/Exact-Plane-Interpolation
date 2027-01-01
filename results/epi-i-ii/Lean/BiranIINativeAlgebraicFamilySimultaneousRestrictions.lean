import BiranIINativeAlgebraicFamilyJointBundle
import BiranIINativeFieldPointBundleKernelOpen
import BiranIIFiniteBinaryGrid

/-! Paper II, Lemma 2.5: the general-tuple clause for arbitrary irreducible algebraic families.
Each family is represented by its actual quotient-bundle map from the constant target. The
printed fixed codimensions and single-test transversality are the hypotheses. The actual
product, joint bundle map, kernel comparison, and dense ground-section rank open are proved, not
assumed. -/
namespace BiranII.NativeAlgebraicFamilySimultaneousRestrictions
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open BiranII.NativeConstantBundlePointFrame BiranII.NativeConstantPointTest
open BiranII.NativeAlgebraicFamilyJointBundle BiranII.NativeFieldPointBundleKernel
open BiranII.NativeFieldPointBundleKernelOpen BiranII.NativeIrreducibleFiniteParameterProduct
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_algebraic_family_simultaneous_restrictions
    {R : CommRingCat.{u}} (hR : IsField R)
    (hAlg : @IsAlgClosed R hR.toField) [CharZero R]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    (A : ι → Over (Spec R)) (hIrred : ∀ i, IrreducibleSpace (A i).left)
    (Q : ∀ i, FiniteLocallyFreeSheaf (A i).left)
    {V : ModuleCat.{u} R} [Module.Finite R V] (d c : ι → ℕ)
    (ρ : ∀ i, V ⟶ ModuleCat.of R (Fin (d i) → R))
    (a : ∀ i, (Scheme.Modules.pullback (A i).hom).obj
      ((tilde.functor R).obj (ModuleCat.of R (Fin (d i) → R))) ⟶ (Q i).obj)
    (hCodim : letI : Field R := hR.toField
      ∀ i (q : Over.mk (𝟙 (Spec R)) ⟶ A i),
        BiranII.codim (nativeAlgebraicFamilySubspace (a i) q) = c i)
    (hTrans : letI : Field R := hR.toField
      ∀ i (U : Submodule R (Fin (d i) → R)),
        ∃ q : Over.mk (𝟙 (Spec R)) ⟶ A i,
          BiranII.transverse U (nativeAlgebraicFamilySubspace (a i) q)) :
    letI : Field R := hR.toField
    ∃ (q₀ : Over.mk (𝟙 (Spec R)) ⟶ ∏ᶜ A) (y₀ : Spec R) (U : (∏ᶜ A).left.Opens),
      q₀.left y₀ ∈ U ∧ Dense (U : Set (∏ᶜ A).left) ∧
      ∀ (q : Over.mk (𝟙 (Spec R)) ⟶ ∏ᶜ A) (y : Spec R), q.left y ∈ U →
      BiranII.bestCorner (BiranII.outerCount (fun i => (ρ i).hom))
        (fun i => (c i : ℤ)) Finset.univ ∅
        (Module.finrank R (BiranII.accepted (fun i => (ρ i).hom)
          (fun i => nativeAlgebraicFamilySubspace (a i) (q ≫ Pi.π A i)) Finset.univ) : ℤ) := by
  let _ : Field R := hR.toField
  let _ : IsAlgClosed R := hAlg
  classical
  let S : ι → ModuleCat.{u} R := fun i => ModuleCat.of R (Fin (d i) → R)
  let r : ∀ i, V →ₗ[R] (Fin (d i) → R) := fun i => (ρ i).hom
  let D : ∀ i, Set (Submodule R (Fin (d i) → R)) :=
    fun i => Set.range (fun q : Over.mk (𝟙 (Spec R)) ⟶ A i =>
      nativeAlgebraicFamilySubspace (a i) q)
  have hOne (i : ι) (U : Submodule R (Fin (d i) → R)) :
      ∃ L ∈ D i, BiranII.codim L = c i ∧ BiranII.transverse U L := by
    obtain ⟨q,hq⟩ := hTrans i U
    exact ⟨nativeAlgebraicFamilySubspace (a i) q,⟨q,rfl⟩,hCodim i q,hq⟩
  obtain ⟨L,hL,hOpt⟩ := BiranII.BinaryTest.pointwise r D c hOne
  have hChoose (i : ι) : ∃ q : Over.mk (𝟙 (Spec R)) ⟶ A i,
      nativeAlgebraicFamilySubspace (a i) q = L i := (hL i).1
  choose qᵢ hqᵢ using hChoose
  let T := ∏ᶜ A
  let q₀ : Over.mk (𝟙 (Spec R)) ⟶ T := Pi.lift qᵢ
  let W (q : Over.mk (𝟙 (Spec R)) ⟶ T) : ∀ i, Submodule R (Fin (d i) → R) :=
    fun i => nativeAlgebraicFamilySubspace (a i) (q ≫ Pi.π A i)
  have hW₀ : W q₀ = L := by
    funext i
    change nativeAlgebraicFamilySubspace (a i) (Pi.lift qᵢ ≫ Pi.π A i) = L i
    rw [Pi.lift_comp_π]
    exact hqᵢ i
  have hOpt₀ : BiranII.bestCorner (BiranII.outerCount r)
      (fun i => (c i : ℤ)) Finset.univ ∅
      (Module.finrank R (BiranII.accepted r (W q₀) Finset.univ) : ℤ) := by
    rw [hW₀]
    exact hOpt
  have hLow (q : Over.mk (𝟙 (Spec R)) ⟶ T) :
      Module.finrank R (BiranII.accepted r (W q₀) Finset.univ) ≤
        Module.finrank R (BiranII.accepted r (W q) Finset.univ) := by
    obtain ⟨I,hI,hEq⟩ := hOpt₀.2
    have hPos := BiranII.every_position r (W q) Finset.univ ∅ I hI
    unfold BiranII.restrictedCount BiranII.zerosOn at hPos
    rw [BiranII.common_empty,inf_top_eq] at hPos
    have hc (i : ι) : BiranII.codim (W q i) = c i :=
      hCodim i (q ≫ Pi.π A i)
    simp only [hc] at hPos
    rw [hEq] at hPos
    exact Int.ofNat_le.mp hPos
  let _ : Module.Projective R V := inferInstance
  let E := nativeConstantBundle T.hom V
  let F := nativeFamilyJointQuotient A Q
  let J : E.obj ⟶ F.obj := nativeFamilyJointTest A Q S ρ a
  let _ : IrreducibleSpace T.left :=
    actual_native_irreducible_finite_parameter_product (k := R) A hIrred
  have hRead (q : Over.mk (𝟙 (Spec R)) ⟶ T) :
      Module.finrank R (BiranII.accepted r (W q) Finset.univ) =
        nativeFieldPointKernelDimension J q.left := by
    have hSub : BiranII.accepted r (W q) Finset.univ =
        ⨅ i, (W q i).comap (r i) := by
      ext v
      change v ∈ BiranII.common (fun i => (W q i).comap (r i)) Finset.univ ↔
        v ∈ ⨅ i, (W q i).comap (r i)
      simp only [BiranII.mem_common,Submodule.mem_iInf,Finset.mem_univ,true_implies]
    rw [hSub]
    exact actual_native_family_joint_field_point_kernel_dimension A Q S ρ a q
  have hY : Nonempty (Spec R) := (inferInstance : Nonempty (PrimeSpectrum R))
  obtain ⟨y₀⟩ := hY
  obtain ⟨U,hU,hDense,hUpper⟩ :=
    actual_native_field_point_bundle_kernel_open_at hR E F J q₀.left y₀
  refine ⟨q₀,y₀,U,hU,hDense,fun q y hy => ?_⟩
  have hle : Module.finrank R (BiranII.accepted r (W q) Finset.univ) ≤
      Module.finrank R (BiranII.accepted r (W q₀) Finset.univ) := by
    rw [hRead q,hRead q₀]
    exact hUpper q.left y hy
  have heq := le_antisymm hle (hLow q)
  change BiranII.bestCorner (BiranII.outerCount r) (fun i => (c i : ℤ))
    Finset.univ ∅ (Module.finrank R (BiranII.accepted r (W q) Finset.univ) : ℤ)
  rw [heq]
  exact hOpt₀

end
end BiranII.NativeAlgebraicFamilySimultaneousRestrictions
