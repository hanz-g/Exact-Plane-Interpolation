import EPINativeScalarWeilRationalSections
import EPINativeBoundaryCartierPolynomialSections
import EPINativeAffineCoordinateNaturality
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The complete native system of an actual signed boundary
divisor has unrescaled polynomial coordinates; its actual scalar
extension has the SAME complete basis, now with coefficient
extension. The native H⁰ rank and the scalar prime roster refer
to the same actual scalar divisor. In particular every actual
scalar section, including each later absolute factor section,
has literal polynomial coefficients in this original basis.
No rescaling by an arbitrary class isomorphism is allowed. -/
namespace EPI.NativeScalarBoundaryPolynomialBasis
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open TauCeti.AlgebraicGeometry SchemeWeilDivisor Scheme.CartierDivisor
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.NativeCartierRationalSectionBasis
open scoped AlgebraicGeometry BigOperators TensorProduct
set_option autoImplicit false
noncomputable section
universe u
private abbrev B (k : Type u) [Field k] := MvPolynomial (Fin 2) k
private abbrev F (k : Type u) [Field k] := FractionRing (B k)

theorem actual_native_scalar_boundary_polynomial_basis
    {k L : Type u} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]
    {P P' X Y : Scheme.{u}}
    [IsIntegral P] [IsIntegral P'] [IsIntegral X] [IsNoetherian X] [IsIntegral Y] [IsNoetherian Y]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    [∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y)]
    [P.Over (Spec (CommRingCat.of k))] [P'.Over (Spec (CommRingCat.of L))]
    [X.Over (Spec (CommRingCat.of k))] [IsProper (X ↘ Spec (CommRingCat.of k))]
    [Y.Over (Spec (CommRingCat.of L))]
    [Nonempty (⊤ : X.Opens)] [Nonempty (⊤ : Y.Opens)]
    (ρ : P' ⟶ P) (g : Y ⟶ X)
    (H : IsPullback g (Y ↘ Spec (CommRingCat.of L)) (X ↘ Spec (CommRingCat.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k L))))
    (β : X ⟶ P) [IsDominant β] (β' : Y ⟶ P') [IsDominant β']
    (hβ : g ≫ β = β' ≫ ρ)
    (j : Spec (CommRingCat.of (B k)) ⟶ P) (j' : Spec (CommRingCat.of (B L)) ⟶ P')
    [IsOpenImmersion j] [IsDominant j] [IsOpenImmersion j'] [IsDominant j']
    (hj : j ≫ (P ↘ Spec (CommRingCat.of k)) = Spec.map (CommRingCat.ofHom (algebraMap k (B k))))
    (hj' : j' ≫ (P' ↘ Spec (CommRingCat.of L)) = Spec.map (CommRingCat.ofHom (algebraMap L (B L))))
    (hChart : j' ≫ ρ = Spec.map (CommRingCat.ofHom (MvPolynomial.map (algebraMap k L))) ≫ j)
    (e : X.functionField ≃ₐ[k] F k) (e' : Y.functionField ≃ₐ[L] F L)
    (hRead : ∀ a : P.functionField, e (β.functionFieldMap a) =
      (j.functionFieldAlgEquivOfIsOpenImmersion hj (F k)) a)
    (hRead' : ∀ a : P'.functionField, e' (β'.functionFieldMap a) =
      (j'.functionFieldAlgEquivOfIsOpenImmersion hj' (F L)) a)
    (D : SchemeWeilDivisor X)
    (hPrime : ∀ p : B k, Irreducible p → ∃ z : CodimensionOnePoint X,
      X.ord (e.symm (algebraMap (B k) (F k) p)) z = 1 ∧
      (∀ a : B k, ¬ p ∣ a → X.ord (e.symm (algebraMap (B k) (F k) a)) z = 0) ∧
      WeilDivisor.coeff D z = 0) :
    ∃ p : CodimensionOnePoint X → CodimensionOnePoint Y,
      (∀ η : CodimensionOnePoint X, g (p η : Y) = (η : X)) ∧ Function.Injective p ∧
      (∀ z : CodimensionOnePoint Y, g (z : Y) ≠ genericPoint X ↔ z ∈ Set.range p) ∧
      let W := WeilDivisor.pushforward p D
      (∀ η : CodimensionOnePoint X, WeilDivisor.coeff W (p η) = WeilDivisor.coeff D η) ∧
      (∀ z : CodimensionOnePoint Y, z ∉ Set.range p → WeilDivisor.coeff W z = 0) ∧
      LineBundleClass.pullback g (weilToLineBundleClassHom X D).toMul =
        (weilToLineBundleClassHom Y W).toMul ∧
      let C := equivCartierDivisorOfUniqueFactorizationMonoid D
      let C' := equivCartierDivisorOfUniqueFactorizationMonoid W
      let m := Module.finrank k Γ(C.sheaf,⊤)
      (∀ n : ℕ, Module.finrank L (Cohomology C'.sheaf n) = Module.finrank k (Cohomology C.sheaf n)) ∧
      Module.finrank L Γ(C'.sheaf,⊤) = m ∧
      ∃ (b : Module.Basis (Fin m) k Γ(C.sheaf,⊤)) (c : Fin m → B k)
        (b' : Module.Basis (Fin m) L Γ(C'.sheaf,⊤)),
        LinearIndependent k c ∧
        (∀ i, algebraMap (B k) (F k) (c i) = e (nativeCartierRationalRead k C (b i))) ∧
        (∀ i, e' (nativeCartierRationalRead L C' (b' i)) =
          algebraMap (B L) (F L) (MvPolynomial.map (algebraMap k L) (c i))) ∧
        ∀ t : Γ(C'.sheaf,⊤), ∃ a : Fin m → L,
          e' (nativeCartierRationalRead L C' t) =
            algebraMap (B L) (F L) (∑ i, a i • MvPolynomial.map (algebraMap k L) (c i)) := by
  classical
  let _ : Flat g := MorphismProperty.of_isPullback H.flip inferInstance
  let _ : IsDominant g := isDominant_iff_genericPoint_eq.mpr g.genericPoint_eq_of_flat
  let _ : IsProper (Y ↘ Spec (CommRingCat.of L)) := MorphismProperty.of_isPullback H inferInstance
  obtain ⟨p,hP,hInj,_,hRange,hCoeff,hOutside,hClass,hRank,hGamma,hLift⟩ :=
    NativeScalarWeilRationalSections.actual_native_scalar_weil_rational_sections g H D
  let W := WeilDivisor.pushforward p D
  let C := equivCartierDivisorOfUniqueFactorizationMonoid D
  let C' := equivCartierDivisorOfUniqueFactorizationMonoid W
  let m := Module.finrank k Γ(C.sheaf,⊤)
  obtain ⟨b,c,hInd,hReadC,_⟩ :=
    NativeBoundaryCartierPolynomialSections.actual_native_boundary_cartier_polynomial_basis k D e hPrime
  let μ : B k →+* B L := MvPolynomial.map (algebraMap k L)
  let _ : IsDominant (Spec.map (CommRingCat.ofHom μ)) := by
    constructor
    change DenseRange (PrimeSpectrum.comap μ)
    apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical μ).mpr
    rw [(RingHom.injective_iff_ker_eq_bot μ).mp
      (MvPolynomial.map_injective (algebraMap k L) (algebraMap k L).injective)]
    exact bot_le
  let _ : IsDominant (j' ≫ ρ) :=
    hChart.symm ▸ inferInstanceAs (IsDominant (Spec.map (CommRingCat.ofHom μ) ≫ j))
  let _ : IsDominant ρ := IsDominant.of_comp j' ρ
  have hLiftI (i : Fin m) : ∃ v : Γ(C'.sheaf,⊤),
      nativeCartierRationalRead L C' v = g.functionFieldMap (nativeCartierRationalRead k C (b i)) :=
    hLift (b i)
  choose v hv using hLiftI
  have hV (i : Fin m) : e' (nativeCartierRationalRead L C' (v i)) =
      algebraMap (B L) (F L) (μ (c i)) := by
    have hOrig : nativeCartierRationalRead k C (b i) = e.symm (algebraMap (B k) (F k) (c i)) :=
      (e.symm_apply_apply _).symm.trans (congrArg e.symm (hReadC i).symm)
    have hn := NativeAffineCoordinateNaturality.actual_native_blowdown_affine_fraction_naturality
      j j' hj hj' ρ μ hChart β β' g hβ e e' hRead hRead' (c i)
    calc
      _ = e' (g.functionFieldMap (nativeCartierRationalRead k C (b i))) := congrArg e' (hv i)
      _ = e' (g.functionFieldMap (e.symm (algebraMap (B k) (F k) (c i)))) :=
        congrArg (fun t : X.functionField => e' (g.functionFieldMap t)) hOrig
      _ = e' (e'.symm (algebraMap (B L) (F L) (μ (c i)))) := congrArg e' hn
      _ = _ := e'.apply_symm_apply _
  let T : L ⊗[k] B k ≃ₗ[L] B L :=
    (MvPolynomial.algebraTensorAlgEquiv (σ:=Fin 2) k L).toLinearEquiv
  have hTI : LinearIndependent L (fun i : Fin m => (1 : L) ⊗ₜ[k] c i) :=
    Module.Flat.linearIndependent_one_tmul hInd
  have hMapEq : T.toLinearMap ∘ (fun i : Fin m => (1 : L) ⊗ₜ[k] c i) =
      fun i : Fin m => μ (c i) := by
    funext i
    change MvPolynomial.algebraTensorAlgEquiv k L ((1 : L) ⊗ₜ[k] c i) = μ (c i)
    exact (MvPolynomial.algebraTensorAlgEquiv_tmul k L (1 : L) (c i)).trans (one_smul L _)
  have hCI : LinearIndependent L (fun i : Fin m => μ (c i)) :=
    hMapEq ▸ hTI.map' T.toLinearMap (LinearMap.ker_eq_bot.mpr T.injective)
  let l : B L →ₗ[L] F L := (IsScalarTower.toAlgHom L (B L) (F L)).toLinearMap
  have hI : LinearIndependent L (fun i : Fin m => l (μ (c i))) :=
    hCI.map' l (LinearMap.ker_eq_bot.mpr (IsFractionRing.injective (B L) (F L)))
  let f : Γ(C'.sheaf,⊤) →ₗ[L] F L :=
    e'.toLinearEquiv.toLinearMap.comp (nativeCartierRationalRead L C')
  have he : f ∘ v = fun i : Fin m => l (μ (c i)) := funext hV
  have hvI : LinearIndependent L v := LinearIndependent.of_comp f (he.symm ▸ hI)
  let _ : C'.sheaf.IsFinitePresentation :=
    Scheme.Modules.isFinitePresentation_of_isInvertible C'.sheaf
  let _ : Module.Finite L (Cohomology C'.sheaf 0) := finite_cohomology_of_isProper L C'.sheaf 0
  let _ : Module.Finite L Γ(C'.sheaf,⊤) :=
    Module.Finite.equiv (cohomologyZeroBaseLinearEquiv L Y C'.sheaf)
  have hCard : Fintype.card (Fin m) = Module.finrank L Γ(C'.sheaf,⊤) := by
    simpa only [Fintype.card_fin] using hGamma.symm
  let b' : Module.Basis (Fin m) L Γ(C'.sheaf,⊤) := basisOfLinearIndependentOfCardEqFinrank' v hvI hCard
  have hb' : ⇑b' = v := coe_basisOfLinearIndependentOfCardEqFinrank' v hvI hCard
  have hV' (i : Fin m) : f (b' i) = l (μ (c i)) := by
    rw [show b' i = v i from congrFun hb' i]
    exact hV i
  refine ⟨p,hP,hInj,hRange,hCoeff,hOutside,hClass,hRank,hGamma,b,c,b',hInd,hReadC,hV',?_⟩
  intro t
  refine ⟨fun i => b'.repr t i,?_⟩
  change f t = l (∑ i, b'.repr t i • μ (c i))
  calc
    _ = f (∑ i, b'.repr t i • b' i) := congrArg f (b'.sum_repr t).symm
    _ = ∑ i, l (b'.repr t i • μ (c i)) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [f.map_smul,hV',l.map_smul]
    _ = _ := (map_sum l _ _).symm

end
end EPI.NativeScalarBoundaryPolynomialBasis
