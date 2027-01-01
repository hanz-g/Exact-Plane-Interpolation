import BiranIINativeResidualBundleMapKernel
import Mathlib.Algebra.Field.IsField

/-! Actual sections of the pullback along a field-valued point.
Use the coefficient ring and the module carried by the native
moduleSpecΓ functor throughout: neither a second commutative-ring
instance nor the separate globalSectionsBaseModule is substituted.
A field is specified by IsField on that very bundled ring. -/
namespace BiranII.NativeFieldPointBundleKernel
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open BiranII.NativeResidualFibreDimensionSemicontinuity
open BiranII.NativeResidualBundleMapKernel
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

def nativeFieldPointFibreDimension {R : CommRingCat.{u}} {X : Scheme.{u}}
    (M : X.Modules) (q : Spec R ⟶ X) : ℕ :=
  Module.finrank R ((moduleSpecΓFunctor (R := R)).obj
    ((Scheme.Modules.pullback q).obj M))

def nativeFieldPointFibreMap {R : CommRingCat.{u}} {X : Scheme.{u}}
    {M N : X.Modules} (f : M ⟶ N) (q : Spec R ⟶ X) :
    (moduleSpecΓFunctor (R := R)).obj ((Scheme.Modules.pullback q).obj M) ⟶
      (moduleSpecΓFunctor (R := R)).obj ((Scheme.Modules.pullback q).obj N) :=
  (moduleSpecΓFunctor (R := R)).map ((Scheme.Modules.pullback q).map f)

def nativeFieldPointKernelDimension {R : CommRingCat.{u}} {X : Scheme.{u}}
    {M N : X.Modules} (f : M ⟶ N) (q : Spec R ⟶ X) : ℕ :=
  Module.finrank R (LinearMap.ker (nativeFieldPointFibreMap f q).hom)

/-- At any field-valued point, the actual pulled-back section dimension
equals the residue-fibre dimension at its image. IsField is a property
of the *same* coefficient ring; it extends the original ring structure. -/
theorem actual_native_field_point_fibre_dimension
    {R : CommRingCat.{u}} (hR : IsField R) {X : Scheme.{u}}
    (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType]
    (q : Spec R ⟶ X) (y : Spec R) :
    nativeFieldPointFibreDimension M q =
      nativeResidualFibreDimension M (q y) := by
  have hLe (n : ℕ) : nativeFieldPointFibreDimension M q ≤ n ↔
      nativeResidualFibreDimension M (q y) ≤ n := by
    let hM (U : X.affineOpens) : Module.Finite Γ(X,U) Γ(M,U) :=
      M.finite_sections_of_isAffineOpen U.val U.property
    let I := M.fittingIdeal hM n
    let Y := Spec R
    let P : Y.Modules := (Scheme.Modules.pullback q).obj M
    let G := moduleSpecΓFunctor (R := R)
    let PΓ := G.obj P
    let _ : P.IsQuasicoherent := inferInstance
    let _ : P.IsFiniteType := inferInstance
    let hP (U : Y.affineOpens) : Module.Finite Γ(Y,U) Γ(P,U) :=
      P.finite_sections_of_isAffineOpen U.val U.property
    let _ : Module.Finite R PΓ := P.finite_moduleSpecΓ
    have hFit : P.fittingIdeal hP n = I.comap q :=
      Scheme.Modules.fittingIdeal_pullback q M n
    let U : Y.affineOpens := ⟨⊤,isAffineOpen_top Y⟩
    let J := TauCeti.fittingIdeal R PΓ n
    let a := (Scheme.ΓSpecIso R).inv.hom
    have hEval : (P.fittingIdeal hP n).ideal U = J.map a := by
      have hActual := P.fittingIdeal_ideal_top_Spec hP n
      change (P.fittingIdeal hP n).ideal U = J.map a at hActual
      exact hActual
    have hAff : P.fittingIdeal hP n = ⊤ ↔ (P.fittingIdeal hP n).ideal U = ⊤ := by
      constructor
      · intro he
        rw [he]
        rfl
      · intro he
        apply Scheme.IdealSheafData.ext_of_isAffine
        exact he
    have hMap : J.map a = ⊤ ↔ J = ⊤ :=
      Ideal.map_eq_top_of_bijective a
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv)
    have hPtop : P.fittingIdeal hP n = ⊤ ↔ J = ⊤ := by
      rw [hAff,hEval]
      exact hMap
    have hDim : J = ⊤ ↔ nativeFieldPointFibreDimension M q ≤ n := by
      let _ : Field R := hR.toField
      change TauCeti.fittingIdeal R PΓ n = ⊤ ↔ Module.finrank R PΓ ≤ n
      exact TauCeti.fittingIdeal_eq_top_iff_finrank_le
    have hComp : I.comap q = ⊤ ↔ q y ∈ I.support.compl := by
      rw [Scheme.IdealSheafData.comap_eq_top_iff]
      constructor
      · intro hq
        have hm : y ∈ q ⁻¹ᵁ I.support.compl := hq.ge (Opens.mem_top _)
        exact (Scheme.Hom.mem_preimage q).mp hm
      · intro hq
        let _ : Field R := hR.toField
        let _ : Subsingleton (Spec R) :=
          (inferInstance : Subsingleton (PrimeSpectrum R))
        apply top_unique
        intro z _
        change q z ∈ I.support.compl
        rw [Subsingleton.elim z y]
        exact hq
    have hRes : nativeResidualFibreDimension M (q y) ≤ n ↔
        q y ∈ I.support.compl :=
      actual_native_residual_fibre_dimension_le_iff M (q y) n
    exact hDim.symm.trans (hPtop.symm.trans
      ((show P.fittingIdeal hP n = ⊤ ↔ I.comap q = ⊤ by rw [hFit]).trans
        (hComp.trans hRes.symm)))
  exact le_antisymm ((hLe _).mpr le_rfl) ((hLe _).mp le_rfl)

/-- Actual pulled-back cokernel sections have the quotient dimension
of the actual linear map in ModuleCat R. This holds over any R. -/
theorem actual_native_field_point_cokernel_dimension
    {R : CommRingCat.{u}} {X : Scheme.{u}} {M N : X.Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (f : M ⟶ N)
    (q : Spec R ⟶ X) :
    nativeFieldPointFibreDimension (cokernel f) q =
      Module.finrank R (((moduleSpecΓFunctor (R := R)).obj
        ((Scheme.Modules.pullback q).obj N)) ⧸
          LinearMap.range (nativeFieldPointFibreMap f q).hom) := by
  let G := moduleSpecΓFunctor (R := R)
  let g := (Scheme.Modules.pullback q).map f
  let e : G.obj ((Scheme.Modules.pullback q).obj (cokernel f)) ≅ cokernel (G.map g) :=
    G.mapIso (PreservesCokernel.iso (Scheme.Modules.pullback q) f) ≪≫
      G.mapIso (Scheme.Modules.tildeCokernelIso g).symm ≪≫
        (tilde.toTildeΓNatIso (R := R)).symm.app (cokernel (G.map g))
  exact (e ≪≫ ModuleCat.cokernelIsoRangeQuotient (G.map g)).toLinearEquiv.finrank_eq

/-- The literal kernel of the actual global sections map at a
field-valued point has the residue kernel dimension of the same map.
No base change of the ambient kernel is used. -/
theorem actual_native_field_point_bundle_kernel_dimension
    {R : CommRingCat.{u}} (hR : IsField R) {X : Scheme.{u}}
    (E F : FiniteLocallyFreeSheaf X) (f : E.obj ⟶ F.obj)
    (q : Spec R ⟶ X) (y : Spec R) :
    nativeFieldPointKernelDimension f q =
      nativeResidualKernelDimension f (q y) := by
  let x : X := q y
  let G := moduleSpecΓFunctor (R := R)
  let P := (Scheme.Modules.pullback q).obj E.obj
  let Q := (Scheme.Modules.pullback q).obj F.obj
  let _ : P.IsQuasicoherent := inferInstance
  let _ : Q.IsQuasicoherent := inferInstance
  let _ : P.IsFiniteType := inferInstance
  let _ : Q.IsFiniteType := inferInstance
  let _ : Module.Finite R (G.obj P) := P.finite_moduleSpecΓ
  let _ : Module.Finite R (G.obj Q) := Q.finite_moduleSpecΓ
  have hK :
      Module.finrank R (LinearMap.range (nativeFieldPointFibreMap f q).hom) +
        nativeFieldPointKernelDimension f q = nativeFieldPointFibreDimension E.obj q := by
    let _ : Field R := hR.toField
    exact (nativeFieldPointFibreMap f q).hom.finrank_range_add_finrank_ker
  have hQ :
      Module.finrank R ((G.obj Q) ⧸ LinearMap.range (nativeFieldPointFibreMap f q).hom) +
        Module.finrank R (LinearMap.range (nativeFieldPointFibreMap f q).hom) =
          nativeFieldPointFibreDimension F.obj q := by
    let _ : Field R := hR.toField
    exact (LinearMap.range (nativeFieldPointFibreMap f q).hom).finrank_quotient_add_finrank
  have hE : nativeFieldPointFibreDimension E.obj q = E.rank x :=
    (actual_native_field_point_fibre_dimension hR E.obj q y).trans
      (actual_native_bundle_residual_fibre_dimension E x)
  have hF : nativeFieldPointFibreDimension F.obj q = F.rank x :=
    (actual_native_field_point_fibre_dimension hR F.obj q y).trans
      (actual_native_bundle_residual_fibre_dimension F x)
  have hC : nativeFieldPointFibreDimension (cokernel f) q =
      nativeResidualFibreDimension (cokernel f) x :=
    actual_native_field_point_fibre_dimension hR (cokernel f) q y
  rw [hE] at hK
  change Module.finrank R (((moduleSpecΓFunctor (R := R)).obj
    ((Scheme.Modules.pullback q).obj F.obj)) ⧸
      LinearMap.range (nativeFieldPointFibreMap f q).hom) + _ =
        nativeFieldPointFibreDimension F.obj q at hQ
  rw [← actual_native_field_point_cokernel_dimension f q,hF,hC] at hQ
  have hRank := actual_native_residual_bundle_kernel_cokernel_rank E F f x
  change nativeFieldPointKernelDimension f q = nativeResidualKernelDimension f x
  omega

end
end BiranII.NativeFieldPointBundleKernel
