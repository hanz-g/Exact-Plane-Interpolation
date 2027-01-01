import TauCeti.AlgebraicGeometry.IdealSheaf.RestrictionEulerCharacteristic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
import TauCeti.AlgebraicGeometry.LineBundle.Dual
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Trivial
import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections

/-! The restriction inequality for the actual line of an effective
Cartier member, including singular or nonreduced members. The kernel
is the actual inverse ideal line tensored with the same ideal, hence
the structure sheaf. No global section lifting is assumed. -/
namespace EPI.NativeCartierMovingRestriction
open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_cartier_moving_line_restriction_HZero
    (k : Type u) [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X]
    [IsProper (X ↘ Spec (.of k))]
    (I : X.IdealSheafData) (hI : I.IsEffectiveCartier) :
    let L := hI.toInvertibleSheaf.dual
    let N := (InvertibleSheaf.pullback I.subschemeι).obj L
    Module.finrank k (Cohomology L.obj 0) ≤
      1 + Module.finrank k (Cohomology N.obj 0) := by
  intro L N
  let : I.subschemeι.IsOver (Spec (.of k)) := ⟨rfl⟩
  let : IsProper (I.subscheme ↘ Spec (.of k)) := by
    change IsProper (I.subschemeι ≫ X ↘ Spec (.of k))
    infer_instance
  let A := hI.toInvertibleSheaf
  let E := (InvertibleSheaf.toFiniteLocallyFree X).obj L
  let eKer : E.obj ⊗ I.sheaf ≅ (InvertibleSheaf.trivial X).obj := by
    change L.obj ⊗ A.obj ≅ (InvertibleSheaf.trivial X).obj
    exact (β_ L.obj A.obj) ≪≫
      whiskerLeftIso A.obj (eqToIso (InvertibleSheaf.dual_obj A)) ≪≫
      A.evaluationDualIsoSheaf ≪≫ (InvertibleSheaf.trivialObjIsoUnit X).symm
  let : FiniteDimensional k (Cohomology (E.obj ⊗ I.sheaf) 0) :=
    (finiteDimensional_cohomology_congr k eKer 0).mpr
      (finite_cohomology_of_isProper k (InvertibleSheaf.trivial X).obj 0)
  let : FiniteDimensional k (Cohomology (E.obj ⊗ 𝟙_ X.Modules) 0) :=
    (finiteDimensional_cohomology_congr k (ρ_ E.obj) 0).mpr
      (finite_cohomology_of_isProper k L.obj 0)
  let eN : ((FiniteLocallyFreeSheaf.pullback I.subschemeι).obj E).obj ≅ N.obj :=
    eqToIso (InvertibleSheaf.pullback_toFiniteLocallyFree_obj_obj I.subschemeι L)
  have hNFin : FiniteDimensional k
      (Cohomology ((FiniteLocallyFreeSheaf.pullback I.subschemeι).obj E).obj 0) :=
    (finiteDimensional_cohomology_congr k eN 0).mpr
      (finite_cohomology_of_isProper k N.obj 0)
  let : FiniteDimensional k (Cohomology (E.obj ⊗ I.pushforwardSubscheme) 0) :=
    (I.finiteDimensional_cohomology_tensor_pushforwardSubscheme_iff k E 0).mpr hNFin
  have hlen := length_cohomology_X₂_le_add k (I.shortExact_tensor_toPushforwardSubscheme E.obj) 0
  change Module.length k (Cohomology (E.obj ⊗ 𝟙_ X.Modules) 0) ≤
    Module.length k (Cohomology (E.obj ⊗ I.sheaf) 0) +
    Module.length k (Cohomology (E.obj ⊗ I.pushforwardSubscheme) 0) at hlen
  rw [Module.length_eq_finrank,Module.length_eq_finrank,Module.length_eq_finrank] at hlen
  have hnat : Module.finrank k (Cohomology (E.obj ⊗ 𝟙_ X.Modules) 0) ≤
      Module.finrank k (Cohomology (E.obj ⊗ I.sheaf) 0) +
      Module.finrank k (Cohomology (E.obj ⊗ I.pushforwardSubscheme) 0) := by
    exact_mod_cast hlen
  have hUnit : Module.finrank k (Cohomology (InvertibleSheaf.trivial X).obj 0) = 1 :=
    finrank_cohomology_zero_trivial_eq_one_of_surjective k
      (X.bijective_baseRingToGlobalSections_of_isAlgClosed_of_isReduced_of_connectedSpace k).surjective
  have hMid : Module.finrank k (Cohomology (E.obj ⊗ 𝟙_ X.Modules) 0) =
      Module.finrank k (Cohomology L.obj 0) :=
    finrank_cohomology_congr k (ρ_ E.obj) 0
  have hKer : Module.finrank k (Cohomology (E.obj ⊗ I.sheaf) 0) = 1 :=
    (finrank_cohomology_congr k eKer 0).trans hUnit
  have hRes : Module.finrank k (Cohomology (E.obj ⊗ I.pushforwardSubscheme) 0) =
      Module.finrank k (Cohomology N.obj 0) := by
    have h := (finrank_cohomology_congr k (I.tensorPushforwardSubschemeIso E) 0).trans
      (Scheme.Hom.finrank_cohomology_pushforward I.subschemeι k
        ((FiniteLocallyFreeSheaf.pullback I.subschemeι).obj E).obj 0)
    exact h.trans (finrank_cohomology_congr k eN 0)
  rwa [hMid,hKer,hRes] at hnat

end
end EPI.NativeCartierMovingRestriction
