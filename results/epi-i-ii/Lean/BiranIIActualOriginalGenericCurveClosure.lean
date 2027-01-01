import TauCeti.AlgebraicGeometry.Morphisms.Flat.Image
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.FlatBaseChange
import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum
import TauCeti.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! Paper II Proposition 2.1: literal schematic closure of a generic
integral closed subscheme on the SAME proper family. The base is an
integral scheme with valuation-ring stalks (the actual smooth curve or
DVR trait). The closure is the actual image ideal of the original
generic inclusion, is proper, integral, flat and surjective over the
base, and its generic pullback is exactly the original closed scheme,
including its ideal and actual map. This supplies the first geometric
step before conservation of degree and the Hilbert-component argument. -/
namespace BiranII.NativeOriginalGenericCurveClosure
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TopologicalSpace IsLocalRing
open AlgebraicGeometry.Scheme.IdealSheafData
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_original_generic_integral_closure
    {S X : Scheme.{u}} [IsIntegral S]
    (hS : ∀ s : S, ValuationRing (S.presheaf.stalk s))
    (r : X ⟶ S) [IsProper r]
    (I : (pullback r (S.fromSpecStalk (genericPoint S))).IdealSheafData)
    [IsIntegral I.subscheme] :
    let τ := S.fromSpecStalk (genericPoint S)
    let j := pullback.fst r τ
    let rη := pullback.snd r τ
    let J := I.map j
    let v := subschemeMap I J j (le_rfl : J ≤ I.map j)
    IsIntegral J.subscheme ∧
      Flat (J.subschemeι ≫ r) ∧
      IsProper (J.subschemeι ≫ r) ∧
      Function.Surjective (J.subschemeι ≫ r) ∧
      J.comap j = I ∧
      IsPullback v (I.subschemeι ≫ rη) (J.subschemeι ≫ r) τ ∧
      v ≫ J.subschemeι = I.subschemeι ≫ j := by
  classical
  intro τ j rη J v
  let _ : Flat τ := inferInstanceAs (Flat (S.fromSpecStalk (genericPoint S)))
  let _ : Mono τ := inferInstanceAs (Mono (S.fromSpecStalk (genericPoint S)))
  let _ : Flat j := inferInstanceAs (Flat (pullback.fst r τ))
  let _ : Mono j := inferInstanceAs (Mono (pullback.fst r τ))
  let _ : IsProper rη := inferInstanceAs (IsProper (pullback.snd r τ))
  let _ : IsProper (I.subschemeι ≫ rη) := inferInstance
  let _ : IsNoetherian (Spec S.functionField) := inferInstance
  let _ : IsNoetherian I.subscheme :=
    TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (I.subschemeι ≫ rη)
  let f := I.subschemeι ≫ j
  let _ : QuasiCompact f := inferInstance
  have hComp : f ≫ r = (I.subschemeι ≫ rη) ≫ τ := by
    dsimp only [f, j, rη]
    rw [Category.assoc, pullback.condition, ← Category.assoc]
  have hInt : IsIntegral J.subscheme := by
    change IsIntegral f.image
    infer_instance
  have hFlat : Flat (J.subschemeι ≫ r) := by
    change Flat (f.imageι ≫ r)
    exact Scheme.Hom.flat_imageι_comp_of_valuationRing (p := r) hS f
      (I.subschemeι ≫ rη) hComp
  have hProper : IsProper (J.subschemeι ≫ r) := inferInstance
  let _ : IsProper (J.subschemeι ≫ r) := hProper
  have hI : J.comap j = I := comap_map_of_flat_of_mono I j
  have hPB : IsPullback v (I.subschemeι ≫ rη) (J.subschemeι ≫ r) τ := by
    exact isPullback_subschemeMap_of_eq hI.symm (IsPullback.of_hasPullback r τ)
  have hv : v ≫ J.subschemeι = I.subschemeι ≫ j :=
    subschemeMap_subschemeι I J j le_rfl
  have hη : genericPoint S ∈ Set.range (J.subschemeι ≫ r) := by
    obtain ⟨x⟩ : Nonempty I.subscheme := inferInstance
    refine ⟨v x,?_⟩
    have he : (J.subschemeι ≫ r) (v x) = τ ((I.subschemeι ≫ rη) x) := by
      simpa only [Scheme.Hom.comp_apply] using congrArg (fun g : I.subscheme ⟶ S => g x) hPB.w
    have hpt : (I.subschemeι ≫ rη) x =
        closedPoint (S.presheaf.stalk (genericPoint S)) := Subsingleton.elim (α := PrimeSpectrum S.functionField) _ _
    rw [he,hpt]
    exact Scheme.fromSpecStalk_closedPoint
  have hClosed : IsClosed (Set.range (J.subschemeι ≫ r)) :=
    (J.subschemeι ≫ r).isClosedMap.isClosed_range
  have hAll := closure_mono (Set.singleton_subset_iff.mpr hη)
  rw [genericPoint_closure S,hClosed.closure_eq] at hAll
  exact ⟨hInt,hFlat,hProper,fun s => hAll (Set.mem_univ s),hI,hPB,hv⟩

end
end BiranII.NativeOriginalGenericCurveClosure
