import TauCeti.AlgebraicGeometry.Curves.HighDegree
import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.Degree
import TauCeti.AlgebraicGeometry.IdealSheaf.TensorSequence
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Dual
/-! The true positive Cartier pole row on a genus-two curve, with the canonical restriction unit. Its boundary onto H¹(O) follows by degree three, not an assumed obstruction rank. -/

namespace EPI.NativeCartierPoleBoundary
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open Scheme.IdealSheafData Scheme.Modules
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology cohomologyδ cohomologyδ_surjective)
open scoped AlgebraicGeometry
universe u

theorem actual_native_genus_two_cartier_pole_boundary
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
    [GeometricallyConnected (X ↘ Spec (.of k))]
    (hg : Module.finrank k (Cohomology (InvertibleSheaf.trivial X).obj 1) = 2)
    (E : X.IdealSheafData) (hE : E.IsEffectiveCartier)
    (hd : hE.toInvertibleSheaf.eulerDegree k = -3) :
    let L := hE.toInvertibleSheaf.dual
    let u := (pullbackPushforwardAdjunction E.subschemeι).unit.app L.obj
    let a := L.obj ◁ E.sheafι ≫ (ρ_ L.obj).hom
    ∃ (e : L.obj ⊗ E.sheaf ≅ 𝟙_ X.Modules)
      (w : (e.inv ≫ a) ≫ u = 0)
      (hS : (ShortComplex.mk (e.inv ≫ a) u w).ShortExact),
      L.eulerDegree k = 3 ∧ Subsingleton (Cohomology L.obj 1) ∧
        Function.Surjective (cohomologyδ hS 0 1 rfl) := by
  let : Smooth (X ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of k))
  let : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton (X ↘ Spec (.of k))
  let : TauCeti.AlgebraicGeometry.RelativeDimensionLE 1 (X ↘ Spec (.of k)) :=
    TauCeti.AlgebraicGeometry.relativeDimensionLE_of_smoothOfRelativeDimension 1 (X ↘ Spec (.of k))
  let : FiniteDimensional k (Cohomology (InvertibleSheaf.trivial X).obj 0) :=
    Scheme.Modules.finite_cohomology_of_isProper k (InvertibleSheaf.trivial X).obj 0
  let : FiniteDimensional k (Cohomology (InvertibleSheaf.trivial X).obj 1) :=
    Scheme.Modules.finite_cohomology_of_isProper k (InvertibleSheaf.trivial X).obj 1
  let L := hE.toInvertibleSheaf.dual
  have hdeg : L.eulerDegree k = 3 := by
    change hE.toInvertibleSheaf.dual.eulerDegree k = 3
    rw [InvertibleSheaf.eulerDegree_dual,hd]
    norm_num
  have hgt : 2 * (Module.finrank k (Cohomology (InvertibleSheaf.trivial X).obj 1) : ℤ) - 2 <
      L.eulerDegree k := by rw [hg,hdeg]; norm_num
  have hVan : Subsingleton (Cohomology L.obj 1) :=
    InvertibleSheaf.subsingleton_cohomology_one_of_smooth_of_two_mul_genus_sub_two_lt_eulerDegree L hgt
  let Q : X.Modules := (pushforward E.subschemeι).obj
    ((Scheme.Modules.pullback E.subschemeι).obj L.obj)
  let u : L.obj ⟶ Q := (pullbackPushforwardAdjunction E.subschemeι).unit.app L.obj
  let S : ShortComplex X.Modules :=
    (ShortComplex.mk _ _ E.sheafι_toPushforwardSubscheme).map (tensorLeft L.obj)
  have hS : S.ShortExact := E.shortExact_tensor_toPushforwardSubscheme L.obj
  let eA : L.obj ⊗ E.sheaf ≅ (𝟙_ X.Modules) :=
    whiskerLeftIso L.obj (eqToIso hE.toInvertibleSheaf_obj.symm) ≪≫
      (β_ L.obj hE.toInvertibleSheaf.obj) ≪≫ hE.toInvertibleSheaf.evaluationDualIso
  let eB : L.obj ⊗ (𝟙_ X.Modules) ≅ L.obj := ρ_ L.obj
  let F : FiniteLocallyFreeSheaf X := (InvertibleSheaf.toFiniteLocallyFree X).obj L
  let t : L.obj ⊗ E.pushforwardSubscheme ⟶ Q := E.tensorPushforwardSubschemeHom L.obj
  let : IsIso t := E.isIso_tensorPushforwardSubschemeHom F
  let eC : L.obj ⊗ E.pushforwardSubscheme ≅ Q := asIso t
  let a : (𝟙_ X.Modules) ⟶ L.obj := eA.inv ≫ S.f ≫ eB.hom
  have hFirst : eA.hom ≫ a = S.f ≫ eB.hom :=
    eA.hom_inv_id_assoc (S.f ≫ eB.hom)
  have hComp : eB.inv ≫ S.g ≫ eC.hom = u :=
    E.tensorPushforwardSubschemeHom_unit L.obj
  have hLast : eB.hom ≫ u = S.g ≫ eC.hom := by
    calc
      _ = eB.hom ≫ (eB.inv ≫ S.g ≫ eC.hom) :=
        congrArg (fun m : L.obj ⟶ Q => eB.hom ≫ m) hComp.symm
      _ = _ := eB.hom_inv_id_assoc (S.g ≫ eC.hom)
  have hw : a ≫ u = 0 := by
    calc
      _ = eA.inv ≫ S.f ≫ (eB.hom ≫ u) := by simp only [a,Category.assoc]
      _ = eA.inv ≫ S.f ≫ S.g ≫ eC.hom := by rw [hLast]
      _ = 0 := by simp
  let T : ShortComplex X.Modules := ShortComplex.mk a u hw
  let c : S ≅ T := ShortComplex.isoMk eA eB eC hFirst hLast
  have hT : T.ShortExact := ShortComplex.shortExact_of_iso c hS
  exact ⟨eA,hw,hT,hdeg,hVan,cohomologyδ_surjective hT 0 1 rfl hVan⟩

end
end EPI.NativeCartierPoleBoundary
