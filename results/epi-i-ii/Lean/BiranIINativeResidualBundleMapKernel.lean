import BiranIINativeResidualFibreDimensionSemicontinuity
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels
import TauCeti.AlgebraicGeometry.Modules.FiniteType
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-! The actual kernel of a map of finite locally free sheaves after
pullback to a residue-field point. Its dimension is upper
semicontinuous on the same arbitrary parameter scheme. The proof
uses the actual cokernel sheaf and its Fitting loci, not chosen
polynomial coordinate matrices or an assumed fibre rank comparison. -/
namespace BiranII.NativeResidualBundleMapKernel
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open BiranII.NativeResidualFibreDimensionSemicontinuity
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

/-- The actual linear map on the global sections of the residue-field pullbacks. -/
def nativeResidualFibreMap {X : Scheme.{u}} {M N : X.Modules} (f : M ⟶ N) (x : X) :
    Γ((Scheme.Modules.pullback (X.fromSpecResidueField x)).obj M,⊤) →ₗ[X.residueField x]
      Γ((Scheme.Modules.pullback (X.fromSpecResidueField x)).obj N,⊤) :=
  ((moduleSpecΓFunctor (R := X.residueField x)).map
    ((Scheme.Modules.pullback (X.fromSpecResidueField x)).map f)).hom

def nativeResidualKernelDimension {X : Scheme.{u}} {M N : X.Modules}
    (f : M ⟶ N) (x : X) : ℕ :=
  Module.finrank (X.residueField x) (LinearMap.ker (nativeResidualFibreMap f x))

/-- The ordinary local rank of a vector bundle is its actual residue-fibre dimension. -/
theorem actual_native_bundle_residual_fibre_dimension
    {X : Scheme.{u}} (E : FiniteLocallyFreeSheaf X) (x : X) :
    nativeResidualFibreDimension E.obj x = E.rank x := by
  let z := X.fromSpecResidueField x
  let y : Spec (X.residueField x) := IsLocalRing.closedPoint (X.residueField x)
  let E' := (FiniteLocallyFreeSheaf.pullback z).obj E
  have hObj : E'.obj = (Scheme.Modules.pullback z).obj E.obj :=
    FiniteLocallyFreeSheaf.pullback_obj_obj z E
  have hRank := FiniteLocallyFreeSheaf.rank_pullback_apply z E y
  have hzy : z y = x := Scheme.fromSpecResidueField_apply x y
  rw [hzy] at hRank
  have hΓ : E'.rank y = Module.finrank (X.residueField x) Γ(E'.obj,⊤) :=
    (FiniteLocallyFreeSheaf.finrank_moduleSpecΓ E' y).symm
  change Module.finrank (X.residueField x) Γ((Scheme.Modules.pullback z).obj E.obj,⊤) = E.rank x
  rw [← hObj]
  exact hΓ.symm.trans hRank

/-- Actual global sections of the pulled-back ambient cokernel are the quotient
by the range of the actual pulled-back map on sections. -/
theorem actual_native_residual_cokernel_dimension
    {X : Scheme.{u}} {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent]
    (f : M ⟶ N) (x : X) :
    nativeResidualFibreDimension (cokernel f) x =
      Module.finrank (X.residueField x)
        (Γ((Scheme.Modules.pullback (X.fromSpecResidueField x)).obj N,⊤) ⧸
          LinearMap.range (nativeResidualFibreMap f x)) := by
  let z := X.fromSpecResidueField x
  let G := moduleSpecΓFunctor (R := X.residueField x)
  let g := (Scheme.Modules.pullback z).map f
  let e : G.obj ((Scheme.Modules.pullback z).obj (cokernel f)) ≅ cokernel (G.map g) :=
    G.mapIso (PreservesCokernel.iso (Scheme.Modules.pullback z) f) ≪≫
      G.mapIso (Scheme.Modules.tildeCokernelIso g).symm ≪≫
        (tilde.toTildeΓNatIso (R := X.residueField x)).symm.app (cokernel (G.map g))
  exact (e ≪≫ ModuleCat.cokernelIsoRangeQuotient (G.map g)).toLinearEquiv.finrank_eq

/-- Dimension bookkeeping for the very same vector-bundle morphism and
its actual cokernel, without identifying the ambient kernel with its pullback. -/
theorem actual_native_residual_bundle_kernel_cokernel_rank
    {X : Scheme.{u}} (E F : FiniteLocallyFreeSheaf X) (f : E.obj ⟶ F.obj) (x : X) :
    nativeResidualKernelDimension f x + F.rank x =
      nativeResidualFibreDimension (cokernel f) x + E.rank x := by
  let z := X.fromSpecResidueField x
  let P := (Scheme.Modules.pullback z).obj E.obj
  let Q := (Scheme.Modules.pullback z).obj F.obj
  let _ : P.IsQuasicoherent := inferInstance
  let _ : Q.IsQuasicoherent := inferInstance
  let _ : P.IsFiniteType := inferInstance
  let _ : Q.IsFiniteType := inferInstance
  let _ : Module.Finite (X.residueField x) Γ(P,⊤) := P.finite_moduleSpecΓ
  let _ : Module.Finite (X.residueField x) Γ(Q,⊤) := Q.finite_moduleSpecΓ
  have hK := (nativeResidualFibreMap f x).finrank_range_add_finrank_ker
  have hQ := (LinearMap.range (nativeResidualFibreMap f x)).finrank_quotient_add_finrank
  change _ + nativeResidualKernelDimension f x = nativeResidualFibreDimension E.obj x at hK
  change _ + _ = nativeResidualFibreDimension F.obj x at hQ
  rw [actual_native_bundle_residual_fibre_dimension E x] at hK
  rw [← actual_native_residual_cokernel_dimension f x,
    actual_native_bundle_residual_fibre_dimension F x] at hQ
  omega

/-- The kernel dimension of the actual residue-fibre map of vector
bundles is upper semicontinuous, on any scheme. -/
theorem actual_native_residual_bundle_kernel_upperSemicontinuous
    {X : Scheme.{u}} (E F : FiniteLocallyFreeSheaf X) (f : E.obj ⟶ F.obj) :
    UpperSemicontinuous (nativeResidualKernelDimension f) := by
  have hC := actual_native_residual_fibre_dimension_upperSemicontinuous (cokernel f)
  intro x n hn
  filter_upwards [E.rank.isLocallyConstant.eventually_eq x,
    F.rank.isLocallyConstant.eventually_eq x,
    hC x (nativeResidualFibreDimension (cokernel f) x + 1)
      (Nat.lt_succ_self _)] with y hE hF hC'
  have hx := actual_native_residual_bundle_kernel_cokernel_rank E F f x
  have hy := actual_native_residual_bundle_kernel_cokernel_rank E F f y
  change E.rank y = E.rank x at hE
  change F.rank y = F.rank x at hF
  rw [hE, hF] at hy
  omega

end
end BiranII.NativeResidualBundleMapKernel
