import BiranIINativeRetainedPlaneFirstReesCharts
import BiranIIOriginalFirstTagOffCartesianGlue
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap

/-! The actual original zero-roster weighted ideal on the same total
first Rees family, carried by the ACTUAL total-space isomorphism over
the native parameter product. Then the same ideal on the actual strict
image subscheme, via the exact image-ideal comap and the subscheme square.
This is not just weighted ideal transport on the ambient plane. -/
namespace BiranII.NativeRetainedPlaneWeightedZeroRosterTransport
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData
open BiranII.NativeRetainedPlaneFirstReesCharts BiranII.OriginalSurfaceAffineZeroMark
open BiranII.OriginalFirstTagOffCartesianGlue
open scoped AlgebraicGeometry BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u w
local notation "projF" F:arg => (Proj.toSpecCoeff (R := F) (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) F))
local notation "ProdF" F:arg => (pullback (projF F) (originalParameterProjection F))

theorem actual_plane_zero_roster_weighted_total_comap
    (k : Type u) [Field k] [Infinite k] {ι : Type w}
    (g : (k × k) ≃ₗ[k] (k × k)) (p : ι → k × k)
    {Z0 Z1 : Scheme.{u}} (E : Z0 ≅ Z1)
    (q0 : Z0 ⟶ ProdF k) (q1 : Z1 ⟶ ProdF k)
    (hQ : E.hom ≫ q1 = q0 ≫ (actualRetainedPlaneParameterIso k g).hom)
    (s : Finset ι) (weight : ι → ℕ) :
    (∏ i ∈ s, ((actualPlaneZeroRosterMark k (fun j => g (p j)) i).ker.comap q1)^weight i).comap E.hom =
      ∏ i ∈ s, ((actualPlaneZeroRosterMark k p i).ker.comap q0)^weight i := by
  let e := actualRetainedPlaneParameterIso k g
  rw [comap_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [comap_pow]
  have h0 : actualPlaneZeroRosterMark k p i ≫ e.hom =
      (Iso.refl (Spec (CommRingCat.of k))).hom ≫ actualPlaneZeroRosterMark k (fun j => g (p j)) i := by
    rw [Iso.refl_hom,Category.id_comp]
    exact actual_plane_zero_roster_mark_move k g p i
  let J := (actualPlaneZeroRosterMark k (fun j => g (p j)) i).ker
  have hJ : J.comap e.hom = (actualPlaneZeroRosterMark k p i).ker :=
    actual_kernel_comap_of_isomorphic_arrows e (Iso.refl (Spec (CommRingCat.of k)))
      (actualPlaneZeroRosterMark k p i) (actualPlaneZeroRosterMark k (fun j => g (p j)) i) h0
  have h : (J.comap q1).comap E.hom = (actualPlaneZeroRosterMark k p i).ker.comap q0 := by
    calc
      _ = J.comap (E.hom ≫ q1) := (comap_comp J E.hom q1).symm
      _ = J.comap (q0 ≫ e.hom) := congrArg (fun f => J.comap f) hQ
      _ = (J.comap e.hom).comap q0 := comap_comp J q0 e.hom
      _ = _ := congrArg (fun K => K.comap q0) hJ
  exact congrArg (fun K : Z0.IdealSheafData => K^weight i) h

private theorem ideal_eqToHom_subschemeι
    {X : Scheme.{u}} {I J : X.IdealSheafData} (h : I = J) :
    (eqToHom (congrArg (fun K : X.IdealSheafData => K.subscheme) h)) ≫ J.subschemeι =
      I.subschemeι := by
  subst J
  rw [eqToHom_refl,Category.id_comp]

theorem actual_strict_image_weighted_subscheme_iso_of_comap
    {Z0 Z1 : Scheme.{u}} (E : Z0 ≅ Z1)
    (I0 K0 : Z0.IdealSheafData) (I1 K1 : Z1.IdealSheafData)
    (hI : I1.comap E.hom = I0) (hK : K1.comap E.hom = K0) :
    ∃ d : I0.subscheme ≅ I1.subscheme,
      d.hom ≫ I1.subschemeι = I0.subschemeι ≫ E.hom ∧
      (K1.comap I1.subschemeι).comap d.hom = K0.comap I0.subschemeι := by
  let C : I0.subscheme ≅ (I1.comap E.hom).subscheme :=
    eqToIso (congrArg (fun K : Z0.IdealSheafData => K.subscheme) hI.symm)
  let B := I1.comapIso E.hom
  let D : pullback E.hom I1.subschemeι ≅ I1.subscheme :=
    asIso (pullback.snd E.hom I1.subschemeι)
  let d := C ≪≫ B ≪≫ D
  have hC : C.hom ≫ (I1.comap E.hom).subschemeι = I0.subschemeι :=
    ideal_eqToHom_subschemeι hI.symm
  have hB : B.hom ≫ pullback.fst E.hom I1.subschemeι = (I1.comap E.hom).subschemeι :=
    I1.comapIso_hom_fst E.hom
  have hD : D.hom ≫ I1.subschemeι = pullback.fst E.hom I1.subschemeι ≫ E.hom :=
    pullback.condition.symm
  have hd : d.hom ≫ I1.subschemeι = I0.subschemeι ≫ E.hom := by
    calc
      _ = C.hom ≫ (B.hom ≫ (D.hom ≫ I1.subschemeι)) := by
        simp only [d,Iso.trans_hom,Category.assoc]
      _ = C.hom ≫ (B.hom ≫ (pullback.fst E.hom I1.subschemeι ≫ E.hom)) :=
        congrArg (fun a => C.hom ≫ (B.hom ≫ a)) hD
      _ = C.hom ≫ ((B.hom ≫ pullback.fst E.hom I1.subschemeι) ≫ E.hom) :=
        congrArg (fun a => C.hom ≫ a) (Category.assoc _ _ _).symm
      _ = C.hom ≫ ((I1.comap E.hom).subschemeι ≫ E.hom) :=
        congrArg (fun a => C.hom ≫ (a ≫ E.hom)) hB
      _ = (C.hom ≫ (I1.comap E.hom).subschemeι) ≫ E.hom := (Category.assoc _ _ _).symm
      _ = _ := congrArg (fun a => a ≫ E.hom) hC
  refine ⟨d,hd,?_⟩
  calc
    _ = K1.comap (d.hom ≫ I1.subschemeι) := (comap_comp K1 d.hom I1.subschemeι).symm
    _ = K1.comap (I0.subschemeι ≫ E.hom) := congrArg (fun a => K1.comap a) hd
    _ = (K1.comap E.hom).comap I0.subschemeι := comap_comp K1 I0.subschemeι E.hom
    _ = _ := congrArg (fun K => K.comap I0.subschemeι) hK

end
end BiranII.NativeRetainedPlaneWeightedZeroRosterTransport
