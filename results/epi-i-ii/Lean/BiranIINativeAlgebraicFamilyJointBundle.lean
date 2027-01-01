import BiranIINativeConstantJointPointKernel
import BiranIINativeIrreducibleFiniteParameterProduct
import BiranIINativeFieldPointBundleKernel

/-! The actual independent algebraic parameter families of II Lemma 2.5.
On the finite product over the original field, pull back every actual
quotient bundle and compose the fixed ground maps. The actual common
kernel has the dimension of the true field-point joint bundle map. -/
namespace BiranII.NativeAlgebraicFamilyJointBundle
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open BiranII.NativeConstantBundlePointFrame BiranII.NativeConstantPointTest
open BiranII.NativeConstantJointPointKernel BiranII.NativeFieldPointBundleKernel
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

/-- The actual subspace at a genuine ground section of a single
parameter family, measured using its actual quotient map. -/
def nativeAlgebraicFamilySubspace
    {R : CommRingCat.{u}} {A : Over (Spec R)} {S : ModuleCat.{u} R}
    {Q : A.left.Modules}
    (a : (Scheme.Modules.pullback A.hom).obj ((tilde.functor R).obj S) ⟶ Q)
    (q : Over.mk (𝟙 (Spec R)) ⟶ A) : Submodule R S :=
  LinearMap.ker (nativeConstantPointTestHom (Over.w q) a).hom

/-- Each genuine quotient bundle pulled back along its own projection
from the true independent-product parameter scheme. -/
def nativeFamilyPulledQuotient
    {R : CommRingCat.{u}} {ι : Type u} [Finite ι]
    (A : ι → Over (Spec R)) (Q : ∀ i, FiniteLocallyFreeSheaf (A i).left)
    (i : ι) : (∏ᶜ A).left.Modules :=
  (Scheme.Modules.pullback (Pi.π A i).left).obj (Q i).obj

/-- The actual common target of all the restrictions is a finite
locally free sheaf, on the true product. -/
def nativeFamilyJointQuotient
    {R : CommRingCat.{u}} {ι : Type u} [Finite ι]
    (A : ι → Over (Spec R)) (Q : ∀ i, FiniteLocallyFreeSheaf (A i).left) :
    FiniteLocallyFreeSheaf (∏ᶜ A).left :=
  ⟨⨁ nativeFamilyPulledQuotient A Q,
    (Scheme.Modules.isFiniteLocallyFree (∏ᶜ A).left).prop_of_isLimit_fan
      (biproduct.isLimit (nativeFamilyPulledQuotient A Q))
      (fun i => ((FiniteLocallyFreeSheaf.pullback (Pi.π A i).left).obj (Q i)).property)⟩

/-- The i-th actual pulled-back quotient condition from the same
constant source, including the original fixed linear map rho_i. -/
def nativeFamilyIndividualPulledTest
    {R : CommRingCat.{u}} {ι : Type u} [Finite ι]
    (A : ι → Over (Spec R)) (Q : ∀ i, FiniteLocallyFreeSheaf (A i).left)
    {V : ModuleCat.{u} R} (S : ι → ModuleCat.{u} R)
    (ρ : ∀ i, V ⟶ S i)
    (a : ∀ i, (Scheme.Modules.pullback (A i).hom).obj ((tilde.functor R).obj (S i)) ⟶ (Q i).obj)
    (i : ι) :
    (Scheme.Modules.pullback (∏ᶜ A).hom).obj ((tilde.functor R).obj V) ⟶
      nativeFamilyPulledQuotient A Q i :=
  nativePullbackPointTest (Over.w (Pi.π A i))
    ((Scheme.Modules.pullback (A i).hom).map ((tilde.functor R).map (ρ i)) ≫ a i)

/-- The one actual joint quotient map of all the independent
parameter factors, with no auxiliary chosen parameter or frame. -/
def nativeFamilyJointTest
    {R : CommRingCat.{u}} {ι : Type u} [Finite ι]
    (A : ι → Over (Spec R)) (Q : ∀ i, FiniteLocallyFreeSheaf (A i).left)
    {V : ModuleCat.{u} R} (S : ι → ModuleCat.{u} R)
    (ρ : ∀ i, V ⟶ S i)
    (a : ∀ i, (Scheme.Modules.pullback (A i).hom).obj ((tilde.functor R).obj (S i)) ⟶ (Q i).obj) :
    (Scheme.Modules.pullback (∏ᶜ A).hom).obj ((tilde.functor R).obj V) ⟶
      ⨁ nativeFamilyPulledQuotient A Q :=
  biproduct.lift (nativeFamilyIndividualPulledTest A Q S ρ a)

/-- The actual ground-module kernel of the joint test on the actual
parameter product is exactly the common inverse image of the true
individual subspaces at the projected tuple. -/
theorem actual_native_family_joint_point_kernel
    {R : CommRingCat.{u}} {ι : Type u} [Finite ι]
    (A : ι → Over (Spec R)) (Q : ∀ i, FiniteLocallyFreeSheaf (A i).left)
    {V : ModuleCat.{u} R} (S : ι → ModuleCat.{u} R)
    (ρ : ∀ i, V ⟶ S i)
    (a : ∀ i, (Scheme.Modules.pullback (A i).hom).obj ((tilde.functor R).obj (S i)) ⟶ (Q i).obj)
    (q : Over.mk (𝟙 (Spec R)) ⟶ ∏ᶜ A) :
    LinearMap.ker (nativeConstantPointTestHom (Over.w q)
      (nativeFamilyJointTest A Q S ρ a)).hom =
    ⨅ i, (nativeAlgebraicFamilySubspace (a i) (q ≫ Pi.π A i)).comap (ρ i).hom := by
  change LinearMap.ker (nativeConstantPointTestHom (Over.w q)
      (biproduct.lift (nativeFamilyIndividualPulledTest A Q S ρ a))).hom = _
  rw [actual_native_constant_joint_point_kernel]
  apply iInf_congr
  intro i
  let P := Pi.π A i
  let G := moduleSpecΓFunctor (R := R)
  let M₁ : ModuleCat.{u} R := G.obj
    ((Scheme.Modules.pullback P.left ⋙ Scheme.Modules.pullback q.left).obj (Q i).obj)
  let M₂ : ModuleCat.{u} R := G.obj ((Scheme.Modules.pullback (q.left ≫ P.left)).obj (Q i).obj)
  let e : M₁ ≅ M₂ := G.mapIso ((Scheme.Modules.pullbackComp q.left P.left).app (Q i).obj)
  let L := nativeConstantPointTestHom (Over.w q)
    (nativeFamilyIndividualPulledTest A Q S ρ a i)
  let J := nativeConstantPointTestHom (Over.w (q ≫ P)) (a i)
  have hcomp : L ≫ e.hom = ρ i ≫ J := by
    change nativeConstantPointTestHom (Over.w q)
      (nativePullbackPointTest (Over.w P)
        ((Scheme.Modules.pullback (A i).hom).map ((tilde.functor R).map (ρ i)) ≫ a i)) ≫
      G.map ((Scheme.Modules.pullbackComp q.left P.left).hom.app (Q i).obj) =
        ρ i ≫ nativeConstantPointTestHom (Over.w (q ≫ P)) (a i)
    exact (actual_native_constant_point_test_pullback (Over.w P) (Over.w q)
      (Over.w (q ≫ P)) ((Scheme.Modules.pullback (A i).hom).map
        ((tilde.functor R).map (ρ i)) ≫ a i)).trans
      (actual_native_constant_point_test_precompose (Over.w (q ≫ P)) (ρ i) (a i))
  change LinearMap.ker L.hom = (LinearMap.ker J.hom).comap (ρ i).hom
  ext v
  simp only [LinearMap.mem_ker,Submodule.mem_comap]
  let l : M₁ := L.hom v
  let w : M₂ := J.hom ((ρ i).hom v)
  have hv := ConcreteCategory.congr_hom hcomp v
  change e.hom.hom l = w at hv
  have hzero : e.hom.hom (0 : M₁) = (0 : M₂) := e.hom.hom.map_zero
  change l = 0 ↔ w = 0
  constructor
  · intro hx
    exact hv.symm.trans ((congrArg e.hom.hom hx).trans hzero)
  · intro hx
    apply e.toLinearEquiv.injective
    change e.hom.hom l = e.hom.hom 0
    exact (hv.trans hx).trans hzero.symm

/-- Actual native field-point kernel dimension of the joint bundle
map equals the dimension of the common inverse image on the original
ground module. The comparison is the restriction of the canonical
constant-source linear isomorphism, not an assumed rank identity. -/
theorem actual_native_family_joint_field_point_kernel_dimension
    {R : CommRingCat.{u}} {ι : Type u} [Finite ι]
    (A : ι → Over (Spec R)) (Q : ∀ i, FiniteLocallyFreeSheaf (A i).left)
    {V : ModuleCat.{u} R} (S : ι → ModuleCat.{u} R)
    (ρ : ∀ i, V ⟶ S i)
    (a : ∀ i, (Scheme.Modules.pullback (A i).hom).obj ((tilde.functor R).obj (S i)) ⟶ (Q i).obj)
    (q : Over.mk (𝟙 (Spec R)) ⟶ ∏ᶜ A) :
    Module.finrank R (⨅ i, (nativeAlgebraicFamilySubspace
      (a i) (q ≫ Pi.π A i)).comap (ρ i).hom : Submodule R V) =
    nativeFieldPointKernelDimension (nativeFamilyJointTest A Q S ρ a) q.left := by
  rw [← actual_native_family_joint_point_kernel A Q S ρ a q]
  let e := ((nativeConstantFibreNatIso (Over.w q)).symm.app V).toLinearEquiv
  let F := nativeFieldPointFibreMap (nativeFamilyJointTest A Q S ρ a) q.left
  change Module.finrank R (LinearMap.ker (F.hom.comp e.toLinearMap)) =
    Module.finrank R (LinearMap.ker F.hom)
  rw [LinearMap.ker_comp]
  exact (e.ofSubmodule' (LinearMap.ker F.hom)).finrank_eq

end
end BiranII.NativeAlgebraicFamilyJointBundle
