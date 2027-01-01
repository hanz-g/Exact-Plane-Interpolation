import EPIPaperIActualFastScalarRelativeGenericProfile
import EPIPaperIModifiedResult
import EPIPaperIThicknessApply
import EPIPaperIEulerPair
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange

/-! The actual scalar line on the strict fast family, not merely the
ambient second blowup. The geometric fibre arrow is constructed from
the already certified same native modification square. The line
identification is read through that same arrow. -/
namespace EPI.Incidence.Coble.ActualSecondGeometry
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.RelativeCurve
open EPI.Incidence.Coble.FastCurve EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.FiberEquation EPI.Incidence.Coble.Cusp
open EPI.Incidence.Coble.TwoWeights
open EPI.Incidence.Coble.Hartogs
open EPI.Incidence.Coble.SectionCurve (Oplus total strictClass)
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Chow
open scoped AlgebraicGeometry
attribute [local instance] Hartogs.over
attribute [local instance 2100] Field.toCommRing
universe u
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {V : Cover T s} {W : Ten → Fin 2 → PowerSeries K}
variable {t : central e ⟶ Surface W}


open EPI.Incidence.Coble.ModifiedCentre (swiftStrict)
open EPI.Incidence.Coble.Thickness (diskMap baseMap)
open EPI.Incidence.Coble.CurveEuler (curveMap)

def actualOriginalSwiftScalarBundle (a : FiberEquation.Complete V W)
    (t : central e ⟶ Surface W) (D : Div) :
    InvertibleSheaf (swiftStrict V t).subscheme :=
  (InvertibleSheaf.pullback (swiftStrict V t).subschemeι).obj
    (actualFastScalarRelativeLine a t D)

theorem actual_original_swift_scalar_generic_fibre
    (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    (d : ModifiedFamily.Simultaneous a h) (i : Function.Injective v) (D : Div) :
    ∃ q : (FiberEquation.curve v 67 f).subscheme ⟶ (swiftStrict V t).subscheme,
      IsPullback q (curveMap v 67 f)
        (baseMap (swiftStrict V t) (diskMap V t)) (PlaneBase.ofRing (genericMap K)) ∧
      Nonempty (((Scheme.Modules.pullback q).obj (actualOriginalSwiftScalarBundle a t D).obj) ≅
        (Scheme.Modules.pullback (FiberEquation.curve v 67 f).subschemeι).obj (Lattice.whole i D).obj) := by
  let Y := swiftStrict V t
  let C := FiberEquation.curve v 67 f
  let m := ModifiedFamily.modified (alphaActualSecondCenter V t) (RelativeCurve.fastIdeal V W)
  obtain ⟨_,_,l,_,b,_,q₀,c,hIso⟩ := actual_fast_scalar_relative_generic a h i D
  let : IsClosedImmersion m := d.fast.closed
  have e₀ := ker_eq_comap_of_isPullback m c
  have eD : Y.comap l = C := by
    change m.ker.comap l = C
    rw [← e₀,ker_subschemeι]
  obtain ⟨q,hq⟩ := ModifiedFamily.closed_over eD
  have hSame : q ≫ Y.subschemeι = q₀ ≫ m := hq.w.symm.trans c.w
  let L : InvertibleSheaf (AlphaActualSecond V t) := actualFastScalarRelativeLine a t D
  let A : LineBundleClass (AlphaActualSecond V t) := mk L
  let L₀ : InvertibleSheaf Y.subscheme := actualOriginalSwiftScalarBundle a t D
  have hL₀ : mk L₀ = LineBundleClass.pullback Y.subschemeι A :=
    (LineBundleClass.pullback_mk Y.subschemeι L).symm
  have h₁ : mk ((InvertibleSheaf.pullback q).obj L₀) =
      LineBundleClass.pullback q (mk L₀) :=
    (LineBundleClass.pullback_mk q L₀).symm
  have h₂ : LineBundleClass.pullback q (mk L₀) =
      LineBundleClass.pullback (q ≫ Y.subschemeι) A :=
    (congrArg (LineBundleClass.pullback q) hL₀).trans
      (LineBundleClass.pullback_comp q Y.subschemeι A)
  have h₃ : LineBundleClass.pullback (q ≫ Y.subschemeι) A =
      mk ((InvertibleSheaf.pullback (q₀ ≫ m)).obj L) :=
    (congrArg (fun k => LineBundleClass.pullback k A) hSame).trans
      (LineBundleClass.pullback_mk (q₀ ≫ m) L)
  obtain ⟨e₁⟩ := mk_eq_mk_iff.mp (h₁.trans (h₂.trans h₃))
  obtain ⟨e₂⟩ := hIso
  exact ⟨q,hq.flip.paste_vert b,⟨e₁ ≪≫ e₂⟩⟩

end
end EPI.Incidence.Coble.ActualSecondGeometry
