import EPIPaperICommonSpecializationExtensions
import EPIPaperICommonSymmetricGraphToOrdinary

/-! I, §7.5. The determinant and the chosen subline determine the quotient of the lifted extension. -/

namespace EPI.FastChain.Specialization
noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry TensorProduct
universe u
variable {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module S N]
  [IsScalarTower R S N]


section
/-! Lift a short exact sequence with specified identifications of its end lines. No strict equality between previously chosen representatives is required. -/
open TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry BiranII.NativeFormalClosedFibreAffine
open Scheme.IdealSheafData
variable {K : Type u} [Field K] {Y : Scheme.{u}}
    [Y.Over (Spec (.of (PowerSeries K)))] [Flat (Y ↘ Spec (.of (PowerSeries K)))]
    [IsProper (Y ↘ Spec (.of (PowerSeries K)))]
    {C : Scheme.{u}} {i : C ⟶ Y} [C.Over (Spec (.of K))]
    (a : IsPullback i (C ↘ Spec (.of K)) (Y ↘ Spec (.of (PowerSeries K)))
      (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))))
include a
open EPI.ActualNormalConnecting BiranII.NativeClosedLineDiagram MonoidalCategory
variable [C.IsProjectiveOver K] (hc : topologicalKrullDim C < (2 : ℕ))
include hc

variable {D E W : C.Modules}

theorem lift_presented (A B : InvertibleSheaf Y)
    (x : (pullback i).obj A.obj ≅ D) (y : (pullback i).obj B.obj ≅ E)
    {f : D ⟶ W} {q : W ⟶ E} {h : f ≫ q = 0} (r : (ShortComplex.mk f q h).ShortExact) :
    ∃ (S : ExtRow A.obj B.obj) (e : (pullback i).obj S.E ≅ W),
      (pullback i).map S.i ≫ e.hom = x.hom ≫ f ∧
      e.hom ≫ q = (pullback i).map S.p ≫ y.hom := by
  have z : (x.hom ≫ f) ≫ (q ≫ y.inv) = 0 := by
    rw [Category.assoc,← Category.assoc f,h,Limits.zero_comp,Limits.comp_zero]
  let k : ShortComplex.mk _ _ z ≅ ShortComplex.mk _ _ h :=
    ShortComplex.isoMk x (Iso.refl W) y (Category.comp_id _).symm
      (by
        change 𝟙 W ≫ q = (q ≫ y.inv) ≫ y.hom
        rw [Category.id_comp,Category.assoc,y.inv_hom_id,Category.comp_id])
  let R : ExtRow ((pullback i).obj A.obj) ((pullback i).obj B.obj) :=
    ⟨W,_,_,z,ShortComplex.shortExact_of_iso k.symm r⟩
  obtain ⟨S,e,hi,hp⟩ := lift_line_extension a hc A B R
  refine ⟨S,e,hi,?_⟩
  change e.hom ≫ q ≫ y.inv = (pullback i).map S.p at hp
  rw [← hp,Category.assoc,Category.assoc,y.inv_hom_id,Category.comp_id]
end

section
/-! The quotient is forced by the subline and determinant, including the comparison on the closed fibre. -/
open TauCeti.AlgebraicGeometry MonoidalCategory
open EPI.Incidence.Coble.TwoWeights.BinaryFrame.Presented
variable {X Z : Scheme.{u}}

def quotientLine (A M : InvertibleSheaf X) : InvertibleSheaf X := M ⊗ A.dual

def quotient_pair (A M : InvertibleSheaf X) :
    A.obj ⊗ (quotientLine A M).obj ≅ M.obj :=
  β_ A.obj (quotientLine A M).obj ≪≫ (A.tensorRightDualEquivalence.unitIso.app M.obj).symm

def row_volume (A M : InvertibleSheaf X) (S : ExtRow A.obj (quotientLine A M).obj) :
    (_root_.SheafOfModules.exteriorPower X.sheaf 2).obj S.E ≅ M.obj :=
  (wedgeIso (L:=A) (N:=quotientLine A M) S.short).symm ≪≫ quotient_pair A M

def endComparison (i : Z ⟶ X) (A B : InvertibleSheaf X) {D E : Z.Modules}
    (x : (pullback i).obj A.obj ≅ D) (δ : D ⊗ E ≅ (pullback i).obj (A.obj ⊗ B.obj)) :
    (pullback i).obj B.obj ≅ E := by
  let H := (InvertibleSheaf.pullback i).obj A
  have : (tensorRight H.obj).IsEquivalence := by
    rw [← H.tensorRightDualEquivalence_inverse]
    infer_instance
  exact (tensorRight H.obj).preimageIso
    (β_ _ H.obj ≪≫ Functor.Monoidal.μIso (pullback i) A.obj B.obj ≪≫
      δ.symm ≪≫ β_ D E ≪≫ (Iso.refl E ⊗ᵢ x.symm))
end

section
/-! Fixing the volume line and just the subline suffices. The lifted middle term has the prescribed determinant. -/
open TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry BiranII.NativeFormalClosedFibreAffine
open Scheme.IdealSheafData
variable {K : Type u} [Field K] {Y : Scheme.{u}}
    [Y.Over (Spec (.of (PowerSeries K)))] [Flat (Y ↘ Spec (.of (PowerSeries K)))]
    [IsProper (Y ↘ Spec (.of (PowerSeries K)))]
    {C : Scheme.{u}} {i : C ⟶ Y} [C.Over (Spec (.of K))]
    (a : IsPullback i (C ↘ Spec (.of K)) (Y ↘ Spec (.of (PowerSeries K)))
      (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))))
include a
open EPI.ActualNormalConnecting BiranII.NativeClosedLineDiagram MonoidalCategory
variable [C.IsProjectiveOver K] (hc : topologicalKrullDim C < (2 : ℕ))
include hc

open EPI.Incidence.Coble.TwoWeights.BinaryFrame.Presented
variable {D E : InvertibleSheaf C} {W : C.Modules}

set_option maxRecDepth 4500 in
theorem lift_with_determinant (A M : InvertibleSheaf Y)
    (x : (pullback i).obj A.obj ≅ D.obj)
    (ε : (_root_.SheafOfModules.exteriorPower C.sheaf 2).obj W ≅ (pullback i).obj M.obj)
    {f : D.obj ⟶ W} {q : W ⟶ E.obj} {h : f ≫ q = 0} (r : (ShortComplex.mk f q h).ShortExact) :
    ∃ (S : ExtRow A.obj (quotientLine A M).obj)
      (y : (pullback i).obj (quotientLine A M).obj ≅ E.obj) (e : (pullback i).obj S.E ≅ W),
      (pullback i).map S.i ≫ e.hom = x.hom ≫ f ∧
      e.hom ≫ q = (pullback i).map S.p ≫ y.hom ∧
      Nonempty ((_root_.SheafOfModules.exteriorPower Y.sheaf 2).obj S.E ≅ M.obj) := by
  let y := endComparison i A (quotientLine A M) x
    (wedgeIso (L:=D) (N:=E) r ≪≫ ε ≪≫ (pullback i).mapIso (quotient_pair A M).symm)
  obtain ⟨S,e,hi,hq⟩ := lift_presented a hc A (quotientLine A M) x y r
  exact ⟨S,y,e,hi,hq,⟨row_volume A M S⟩⟩
end

end
end EPI.FastChain.Specialization
