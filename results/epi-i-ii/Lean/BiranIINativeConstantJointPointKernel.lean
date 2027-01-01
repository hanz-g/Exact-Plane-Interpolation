import BiranIINativeConstantPointTest
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-! The genuine joint map of all actual quotient-bundle conditions at
the same ground point. Pullback and affine global sections are additive,
so they preserve the very same finite biproduct. Its kernel is exactly
the intersection of the individual canonical point-test kernels. -/
namespace BiranII.NativeConstantJointPointKernel
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules
open BiranII.NativeConstantBundlePointFrame BiranII.NativeConstantPointTest
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

/-- The actual finite joint quotient test has precisely the common
kernel of its actual pointwise component maps, including the empty
finite label set. There is no assumed rank readback. -/
theorem actual_native_constant_joint_point_kernel
    {R : CommRingCat.{u}} {T : Scheme.{u}} {p : T ⟶ Spec R}
    {q : Spec R ⟶ T} (h : q ≫ p = 𝟙 (Spec R)) {ι : Type u} [Finite ι]
    {V : ModuleCat.{u} R} (Q : ι → T.Modules)
    (a : ∀ i, (Scheme.Modules.pullback p).obj ((tilde.functor R).obj V) ⟶ Q i) :
    LinearMap.ker (nativeConstantPointTestHom h (biproduct.lift a)).hom =
      ⨅ i, LinearMap.ker (nativeConstantPointTestHom h (a i)).hom := by
  let H := Scheme.Modules.pullback q ⋙ moduleSpecΓFunctor (R := R)
  let _ : H.Additive := inferInstance
  let _ : PreservesBiproduct Q H := inferInstance
  let Z : ι → ModuleCat.{u} R := H.obj ∘ Q
  let e : H.obj (⨁ Q) ≅ ModuleCat.of R (∀ i, Z i) :=
    H.mapBiproduct Q ≪≫ biproduct.isoProduct Z ≪≫ ModuleCat.piIsoPi Z
  let J := nativeConstantPointTestHom h (biproduct.lift a)
  have hPi (i : ι) :
      e.hom ≫ ModuleCat.ofHom (LinearMap.proj i : (∀ j, Z j) →ₗ[R] Z i) =
        H.map (biproduct.π Q i) := by
    simp only [e,Iso.trans_hom,Category.assoc,ModuleCat.piIsoPi_hom_ker_subtype,
      biproduct.isoProduct_hom,Functor.mapBiproduct_hom]
    let b : H.obj (⨁ Q) ⟶ ⨁ Z :=
      biproduct.lift (f := Z) (fun j => H.map (biproduct.π Q j))
    let c : (⨁ Z) ⟶ ∏ᶜ Z := Pi.lift (biproduct.π Z)
    have hP : c ≫ Pi.π Z i = biproduct.π Z i :=
      Pi.lift_comp_π (biproduct.π Z) i
    have hB : b ≫ biproduct.π Z i = H.map (biproduct.π Q i) :=
      biproduct.lift_π (f := Z) (fun j => H.map (biproduct.π Q j)) i
    change b ≫ (c ≫ Pi.π Z i) = H.map (biproduct.π Q i)
    exact (congrArg (fun x => b ≫ x) hP).trans hB
  have hProj (i : ι) :
      J ≫ e.hom ≫ ModuleCat.ofHom (LinearMap.proj i : (∀ j, Z j) →ₗ[R] Z i) =
        nativeConstantPointTestHom h (a i) := by
    rw [hPi i]
    let v := (nativeConstantFibreNatIso h).inv.app V
    let b : (Scheme.Modules.pullback p).obj ((tilde.functor R).obj V) ⟶ ⨁ Q :=
      biproduct.lift (f := Q) a
    let c := biproduct.π Q i
    have hComp : b ≫ c = a i := biproduct.lift_π (f := Q) a i
    have hMap : H.map (b ≫ c) = H.map b ≫ H.map c := H.map_comp b c
    change (v ≫ H.map b) ≫ H.map c = v ≫ H.map (a i)
    calc
      (v ≫ H.map b) ≫ H.map c = v ≫ (H.map b ≫ H.map c) := Category.assoc _ _ _
      _ = v ≫ H.map (b ≫ c) := congrArg (fun x => v ≫ x) hMap.symm
      _ = v ≫ H.map (a i) := congrArg (fun x => v ≫ H.map x) hComp
  have hVal (v : V) (i : ι) :
      (e.hom (J.hom v)) i = (nativeConstantPointTestHom h (a i)).hom v := by
    have hv := ConcreteCategory.congr_hom (hProj i) v
    exact hv
  ext v
  simp only [Submodule.mem_iInf,LinearMap.mem_ker]
  change J.hom v = 0 ↔ ∀ i, (nativeConstantPointTestHom h (a i)).hom v = 0
  constructor
  · intro hv i
    have hvi := hVal v i
    rw [hv,map_zero] at hvi
    exact hvi.symm
  · intro hv
    apply e.toLinearEquiv.injective
    change e.hom (J.hom v) = e.hom 0
    rw [map_zero]
    funext i
    exact (hVal v i).trans (hv i)

end
end BiranII.NativeConstantJointPointKernel
