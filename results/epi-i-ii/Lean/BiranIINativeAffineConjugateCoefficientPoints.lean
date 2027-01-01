import BiranIINativeConjugateCoefficientImage
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic
import Mathlib.AlgebraicGeometry.AffineScheme

/-! The actual affine coefficient point u on the actual finite-type
parameter U over algebraically closed k and its k-fixed conjugate
factor through the same reduced image. The common scalar-extended
affine parameter D is the literal tensor of that image with K;
both evaluation points and the native scheme map γ retain the
exact ground and evaluation equations. No line-spread existence
is asserted. -/
namespace BiranII.NativeAffineConjugateCoefficientPoints
open AlgebraicGeometry CategoryTheory Algebra TensorProduct
open scoped AlgebraicGeometry TensorProduct
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_affine_conjugate_coefficient_points
    (k K : Type u) [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
    (σ : K ≃ₐ[k] K) {U : Scheme.{u}} [IsAffine U]
    (q : U ⟶ Spec (.of k)) [LocallyOfFiniteType q]
    (u : Spec (.of K) ⟶ U)
    (hu : u ≫ q = Spec.map (CommRingCat.ofHom (algebraMap k K))) :
    let A := Γ(U, ⊤)
    let κ : CommRingCat.of k ⟶ A := Spec.preimage (U.isoSpec.inv ≫ q)
    letI : Algebra k A := κ.hom.toAlgebra
    ∃ φ : A →ₐ[k] K,
      let B := φ.range
      let D := K ⊗[k] B
      Algebra.FiniteType k B ∧ IsDomain B ∧ Algebra.FiniteType K D ∧
      IsNoetherianRing D ∧ IsDomain D ∧ ConnectedSpace (PrimeSpectrum D) ∧
      Spec.map (CommRingCat.ofHom φ.toRingHom) = u ≫ U.isoSpec.hom ∧
      RingHom.ker (σ.toAlgHom.comp φ).toRingHom = RingHom.ker φ.toRingHom ∧
      ∃ (u₀ u₁ : D →ₐ[K] K) (γ : Spec (.of D) ⟶ U),
        γ = Spec.map (CommRingCat.ofHom
          (((Algebra.TensorProduct.includeRight : B →ₐ[k] D).comp φ.rangeRestrict).toRingHom))
            ≫ U.isoSpec.inv ∧
        γ ≫ q = Spec.map (CommRingCat.ofHom (algebraMap K D)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap k K)) ∧
        Spec.map (CommRingCat.ofHom u₀.toRingHom) ≫ γ = u ∧
        Spec.map (CommRingCat.ofHom u₁.toRingHom) ≫ γ =
          Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom) ≫ u := by
  classical
  intro A κ
  let _ : Algebra k A := κ.hom.toAlgebra
  let φ₀ : A ⟶ CommRingCat.of K := Spec.preimage (u ≫ U.isoSpec.hom)
  have hκ : Spec.map κ = U.isoSpec.inv ≫ q := Spec.map_preimage _
  have hφ₀ : Spec.map φ₀ = u ≫ U.isoSpec.hom := Spec.map_preimage _
  have hComp : κ ≫ φ₀ = CommRingCat.ofHom (algebraMap k K) := by
    apply Spec.map_injective
    calc
      _ = Spec.map φ₀ ≫ Spec.map κ := Spec.map_comp _ _
      _ = (u ≫ U.isoSpec.hom) ≫ (U.isoSpec.inv ≫ q) := by rw [hφ₀,hκ]
      _ = u ≫ q := by simp only [Category.assoc,Iso.hom_inv_id_assoc]
      _ = _ := hu
  let φ : A →ₐ[k] K :=
    { φ₀.hom with
      commutes' := by
        intro x
        change φ₀.hom (κ.hom x) = algebraMap k K x
        exact congrArg (fun f : CommRingCat.of k ⟶ CommRingCat.of K => f.hom x) hComp }
  have hNative : LocallyOfFiniteType (Spec.map κ) :=
    hκ.symm ▸ (inferInstance : LocallyOfFiniteType (U.isoSpec.inv ≫ q))
  let _ : Algebra.FiniteType k A := RingHom.finiteType_algebraMap.mp
    (show (algebraMap k A).FiniteType from (LocallyOfFiniteType.SpecMap_iff κ).mp hNative)
  obtain ⟨hBFT,hBD,hDFT,hDN,hDD,hDC,hKer,_hVal,_hVal',u₀,u₁,_hLeft,hRight⟩ :=
    BiranII.NativeConjugateCoefficientImage.actual_native_conjugate_coefficient_image k A K φ σ
  let B := φ.range
  let D := K ⊗[k] B
  let γMap : A →ₐ[k] D := (Algebra.TensorProduct.includeRight : B →ₐ[k] D).comp φ.rangeRestrict
  let γ : Spec (.of D) ⟶ U :=
    Spec.map (CommRingCat.ofHom γMap.toRingHom) ≫ U.isoSpec.inv
  have hGroundMap : κ ≫ CommRingCat.ofHom γMap.toRingHom =
      CommRingCat.ofHom (algebraMap k K) ≫ CommRingCat.ofHom (algebraMap K D) := by
    apply CommRingCat.hom_ext
    ext x
    change γMap (algebraMap k A x) = algebraMap K D (algebraMap k K x)
    exact (γMap.commutes x).trans (IsScalarTower.algebraMap_apply k K D x)
  have hGround : γ ≫ q = Spec.map (CommRingCat.ofHom (algebraMap K D)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k K)) := by
    calc
      _ = Spec.map (CommRingCat.ofHom γMap.toRingHom) ≫ (U.isoSpec.inv ≫ q) :=
        Category.assoc _ _ _
      _ = Spec.map (CommRingCat.ofHom γMap.toRingHom) ≫ Spec.map κ :=
        congrArg (fun a : Spec A ⟶ Spec (.of k) =>
          Spec.map (CommRingCat.ofHom γMap.toRingHom) ≫ a) hκ.symm
      _ = Spec.map (κ ≫ CommRingCat.ofHom γMap.toRingHom) := (Spec.map_comp _ _).symm
      _ = Spec.map (CommRingCat.ofHom (algebraMap k K) ≫
          CommRingCat.ofHom (algebraMap K D)) := congrArg Spec.map hGroundMap
      _ = _ := Spec.map_comp _ _
  have hEval₀ : (CommRingCat.ofHom γMap.toRingHom) ≫
      CommRingCat.ofHom u₀.toRingHom = φ₀ := by
    apply CommRingCat.hom_ext
    ext x
    change u₀ (1 ⊗ₜ[k] φ.rangeRestrict x) = φ₀.hom x
    exact (hRight (φ.rangeRestrict x)).1
  have hEval₁ : (CommRingCat.ofHom γMap.toRingHom) ≫
      CommRingCat.ofHom u₁.toRingHom = φ₀ ≫ CommRingCat.ofHom σ.toRingEquiv.toRingHom := by
    apply CommRingCat.hom_ext
    ext x
    change u₁ (1 ⊗ₜ[k] φ.rangeRestrict x) = σ (φ₀.hom x)
    exact (hRight (φ.rangeRestrict x)).2
  have hRead : Spec.map φ₀ ≫ U.isoSpec.inv = u := by
    rw [hφ₀,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  have hPoint₀ : Spec.map (CommRingCat.ofHom u₀.toRingHom) ≫ γ = u := by
    change Spec.map (CommRingCat.ofHom u₀.toRingHom) ≫
      (Spec.map (CommRingCat.ofHom γMap.toRingHom) ≫ U.isoSpec.inv) = u
    rw [← Category.assoc,← Spec.map_comp,hEval₀,hRead]
  have hPoint₁ : Spec.map (CommRingCat.ofHom u₁.toRingHom) ≫ γ =
      Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom) ≫ u := by
    change Spec.map (CommRingCat.ofHom u₁.toRingHom) ≫
      (Spec.map (CommRingCat.ofHom γMap.toRingHom) ≫ U.isoSpec.inv) = _
    rw [← Category.assoc,← Spec.map_comp,hEval₁,Spec.map_comp,Category.assoc,hRead]
  exact ⟨φ,hBFT,hBD,hDFT,hDN,hDD,hDC,hφ₀,hKer,u₀,u₁,γ,rfl,hGround,hPoint₀,hPoint₁⟩

end
end BiranII.NativeAffineConjugateCoefficientPoints
