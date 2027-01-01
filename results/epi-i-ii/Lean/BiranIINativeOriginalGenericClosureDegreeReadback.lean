import BiranIINativeAffineResidueStalkTriangle
import BiranIINativeOriginalGenericClosureDegree
import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.FunctionField

/-! The actual generic curve degree is the literal generic-residue
degree of the SAME original schematic closure. The field map from
the function-field stalk to the affine prime's residue field is
canonical, and the native Cartesian generic-recovery square gives
the field-extension square. No finite-extension descent is asserted. -/
namespace BiranII.NativeOriginalGenericClosureDegreeReadback
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData TauCeti.AlgebraicGeometry
open BiranII.NativeOriginalGenericClosureDegree BiranII.NativeOriginalFlatCurveDegree
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_original_generic_closure_degree_readback
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of R))]
    [IsProper (X ↘ Spec (CommRingCat.of R))]
    (I : (pullback (X ↘ Spec (CommRingCat.of R))
      ((Spec (CommRingCat.of R)).fromSpecStalk
        (genericPoint (Spec (CommRingCat.of R))))).IdealSheafData)
    [IsIntegral I.subscheme] (hI : topologicalKrullDim I.subscheme ≤ 1) :
    let S := Spec (CommRingCat.of R)
    let r := X ↘ S
    let p : PrimeSpectrum R := genericPoint S
    let τ := S.fromSpecStalk p
    let j := pullback.fst r τ
    let J := I.map j
    let fI := I.subschemeι ≫ pullback.snd r τ
    letI : I.subscheme.Over (Spec (CommRingCat.of S.functionField)) := ⟨fI⟩
    let g := J.subschemeι ≫ r
    letI : J.subscheme.Over (Spec (CommRingCat.of R)) := ⟨g⟩
    ∀ L : InvertibleSheaf X,
      ((InvertibleSheaf.pullback (I.subschemeι ≫ j)).obj L).eulerDegree S.functionField =
      originalFibreDegree ((InvertibleSheaf.pullback J.subschemeι).obj L) p := by
  intro S r p τ j J fI g
  let _ : I.subscheme.Over (Spec (CommRingCat.of S.functionField)) := ⟨fI⟩
  let _ : J.subscheme.Over (Spec (CommRingCat.of R)) := ⟨g⟩
  let F := S.functionField
  let _ : Field F := inferInstanceAs (Field S.functionField)
  let _ : IsProper r := inferInstanceAs (IsProper (X ↘ Spec (CommRingCat.of R)))
  let _ : IsProper fI := inferInstanceAs (IsProper (I.subschemeι ≫ pullback.snd r τ))
  let _ : CompactSpace I.subscheme := QuasiCompact.compactSpace_of_compactSpace fI
  let _ : QuasiSeparatedSpace I.subscheme := quasiSeparatedSpace_of_quasiSeparated fI
  let v := subschemeMap I J j (le_rfl : J ≤ I.map j)
  obtain ⟨_hDim,hPB,_hConst⟩ := actual_native_original_generic_closure_degree (R := R) I hI
  have hPB' : IsPullback v fI g τ := hPB
  let a := Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))
  let e := Scheme.Spec.residueFieldIso (CommRingCat.of R) p
  let φ : F →+* p.asIdeal.ResidueField := (S.residue p ≫ e.hom).hom
  let _ : Algebra F p.asIdeal.ResidueField := φ.toAlgebra
  let b := Spec.map (CommRingCat.ofHom (algebraMap F p.asIdeal.ResidueField))
  have hb : b ≫ τ = a :=
    BiranII.NativeAffineResidueStalkTriangle.actual_native_affine_residue_stalk_triangle
      (CommRingCat.of R) p
  let C := pullback g a
  let jC := pullback.fst g a
  let rC := pullback.snd g a
  let _ : C.Over (Spec (CommRingCat.of p.asIdeal.ResidueField)) := ⟨rC⟩
  have hComm : jC ≫ g = (rC ≫ b) ≫ τ := by
    rw [Category.assoc,hb]
    exact pullback.condition
  let m := hPB'.lift jC (rC ≫ b) hComm
  have hmV : m ≫ v = jC := hPB'.lift_fst _ _ _
  have hmF : m ≫ fI = rC ≫ b := hPB'.lift_snd _ _ _
  have hOuter : IsPullback (m ≫ v) rC g (b ≫ τ) := by
    rw [hmV,hb]
    exact IsPullback.of_hasPullback g a
  have hField : IsPullback m rC fI b := hOuter.of_right hmF hPB'
  have hv : v ≫ J.subschemeι = I.subschemeι ≫ j := subschemeMap_subschemeι I J j le_rfl
  have hSame : m ≫ (I.subschemeι ≫ j) = jC ≫ J.subschemeι := by
    rw [← hv,← Category.assoc,hmV]
  intro L
  let LI := (InvertibleSheaf.pullback (I.subschemeι ≫ j)).obj L
  let K := (InvertibleSheaf.pullback J.subschemeι).obj L
  let ML := (InvertibleSheaf.pullback m).obj LI
  let KC := (InvertibleSheaf.pullback jC).obj K
  let e₁ : ML.obj ≅
      (Scheme.Modules.pullback (m ≫ (I.subschemeι ≫ j))).obj L.obj :=
    (Scheme.Modules.pullbackComp m (I.subschemeι ≫ j)).app L.obj
  let e₂ : KC.obj ≅ (Scheme.Modules.pullback (jC ≫ J.subschemeι)).obj L.obj :=
    (Scheme.Modules.pullbackComp jC J.subschemeι).app L.obj
  let e₀ : ML.obj ≅ KC.obj :=
    e₁ ≪≫ eqToIso (congrArg (fun f => (Scheme.Modules.pullback f).obj L.obj) hSame) ≪≫ e₂.symm
  have hDeg : ML.eulerDegree p.asIdeal.ResidueField = LI.eulerDegree F :=
    InvertibleSheaf.eulerDegree_pullback hField LI
  have hEq : ML.eulerDegree p.asIdeal.ResidueField = KC.eulerDegree p.asIdeal.ResidueField :=
    InvertibleSheaf.eulerDegree_congr p.asIdeal.ResidueField e₀
  exact hDeg.symm.trans hEq

end
end BiranII.NativeOriginalGenericClosureDegreeReadback
