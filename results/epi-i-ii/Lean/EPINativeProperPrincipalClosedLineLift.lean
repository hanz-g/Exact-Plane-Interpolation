import EPIThickeningTensor
import BiranIINativeClosedLineDiagram
import TauCeti.AlgebraicGeometry.IdealSheaf.TensorSequence
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import Mathlib.RingTheory.Nakayama

/-! A principal closed fibre with its actual global ideal frame.
Closed H¹ vanishing forces multiplication by the base parameter
to be onto on finite proper H¹. Nakayama then gives total H¹ zero and
surjectivity of the literal adjunction unit on global sections.
The scalar is the specified base element, not a guessed line-class iso. -/
namespace EPI.NativeProperPrincipalClosedLineLift
open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry
open Scheme.IdealSheafData Scheme.Modules
open BiranII.NativeClosedLineDiagram
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_proper_principal_closed_line_lift
    (R : Type u) [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
    (r : R) (hr : r ∈ Ring.jacobson R) (I : X.IdealSheafData)
    (e : SheafOfModules.unit X.ringCatSheaf ≅ I.sheaf)
    (he : e.hom ≫ I.sheafι =
      globalSectionsSmul (SheafOfModules.unit X.ringCatSheaf) (baseRingToGlobalSections R X r))
    (L : InvertibleSheaf X)
    (hClosed : Subsingleton (Cohomology (nativePushPullLine I.subschemeι L.obj) 1)) :
    Subsingleton (Cohomology L.obj 1) ∧
      Function.Surjective ((nativePushPullLineUnit I.subschemeι L.obj).app ⊤) := by
  let M := L.obj
  let T := tensorLeft M
  let S₀ := ShortComplex.mk _ _ I.sheafι_toPushforwardSubscheme
  let S := S₀.map T
  have hS : S.ShortExact := I.shortExact_tensor_toPushforwardSubscheme M
  let E : FiniteLocallyFreeSheaf X := (InvertibleSheaf.toFiniteLocallyFree X).obj L
  let p : S.X₃ ⟶ nativePushPullLine I.subschemeι M := I.tensorPushforwardSubschemeHom M
  let : IsIso p := I.isIso_tensorPushforwardSubschemeHom E
  have hC : Subsingleton (Cohomology S.X₃ 1) :=
    (Scheme.Modules.subsingleton_cohomology_congr (asIso p) 1).mpr hClosed
  let eT : S.X₂ ≅ S.X₁ := T.mapIso e
  have hE : eT.hom ≫ S.f =
      globalSectionsSmul S.X₂ (baseRingToGlobalSections R X r) := by
    let U : X.Modules := SheafOfModules.unit X.ringCatSheaf
    let a : U ⟶ I.sheaf := e.hom
    let b : I.sheaf ⟶ U := I.sheafι
    have hab : a ≫ b = globalSectionsSmul U (baseRingToGlobalSections R X r) := he
    change T.map a ≫ T.map b = globalSectionsSmul (T.obj U) (baseRingToGlobalSections R X r)
    calc
      _ = T.map (a ≫ b) := (T.map_comp a b).symm
      _ = T.map (globalSectionsSmul U (baseRingToGlobalSections R X r)) :=
        congrArg (fun f : U ⟶ U => T.map f) hab
      _ = _ := EPI.ExtRow.Thickening.scalar_tensor M (baseRingToGlobalSections R X r)
  have hF : Function.Surjective (cohomologyMap S.f 1) := by
    intro y
    exact (exact_cohomologyMap_cohomologyMap hS 1 y).mp (hC.elim _ _)
  let : Module.Finite R (Cohomology M 1) := Scheme.Modules.finite_cohomology_of_isProper R M 1
  let u : S.X₂ ≅ M := ρ_ M
  let : Module.Finite R (Cohomology S.X₂ 1) :=
    Module.Finite.equiv (cohomologyBaseLinearEquivOfIso R u 1).symm
  have hsmul (y : Cohomology S.X₂ 1) : ∃ x : Cohomology S.X₂ 1, r • x = y := by
    obtain ⟨z,hz⟩ := hF y
    obtain ⟨x,hx⟩ := (cohomologyBaseLinearEquivOfIso R eT 1).surjective z
    refine ⟨x,?_⟩
    have hh : cohomologyMapBaseLinear R X (eT.hom ≫ S.f) 1 x = y := by
      rw [cohomologyMapBaseLinear_comp,LinearMap.comp_apply,← cohomologyBaseLinearEquivOfIso_apply,hx]
      exact hz
    rw [hE] at hh
    calc
      r • x = (baseRingToGlobalSections R X r) • x := base_smul_cohomology R X S.X₂ 1 r x
      _ = cohomologyMap (globalSectionsSmul S.X₂ (baseRingToGlobalSections R X r)) 1 x :=
        (Scheme.Modules.cohomologyMap_globalSectionsSmul_apply S.X₂ 1
          (baseRingToGlobalSections R X r) x).symm
      _ = y := hh
  have hTop : (⊤ : Submodule R (Cohomology S.X₂ 1)) ≤
      Ideal.span {r} • ⊤ := by
    intro y _
    obtain ⟨x,hx⟩ := hsmul y
    rw [← hx]
    exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton r)) Submodule.mem_top
  have hZero : (⊤ : Submodule R (Cohomology S.X₂ 1)) = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson (Ideal.span {r}) _
      Module.Finite.fg_top hTop (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hr))
  have hU : Subsingleton (Cohomology S.X₂ 1) := by
    refine subsingleton_of_forall_eq 0 fun x => ?_
    have hx : x ∈ (⊤ : Submodule R (Cohomology S.X₂ 1)) := Submodule.mem_top
    rw [hZero] at hx
    exact (Submodule.mem_bot R).mp hx
  have hTotal : Subsingleton (Cohomology M 1) :=
    (Scheme.Modules.subsingleton_cohomology_congr u 1).mp hU
  have hKer : Subsingleton (Cohomology (M ⊗ I.sheaf) 1) :=
    (Scheme.Modules.subsingleton_cohomology_congr eT 1).mp hU
  let v : M ⟶ M ⊗ I.pushforwardSubscheme :=
    (ρ_ M).inv ≫ M ◁ I.toPushforwardSubscheme
  have hv : Function.Surjective (v.app ⊤) :=
    I.surjective_tensorRestriction_of_subsingleton_cohomology_one M hKer
  have hp : Function.Surjective (p.app ⊤) :=
    (ConcreteCategory.bijective_of_isIso (p.app ⊤)).surjective
  have hu : v ≫ p = nativePushPullLineUnit I.subschemeι M := by
    simpa only [v,p,Category.assoc] using I.tensorPushforwardSubschemeHom_unit M
  refine ⟨hTotal,?_⟩
  intro y
  obtain ⟨x,hx⟩ := hp.comp hv y
  have h := congrArg (fun z : M ⟶ nativePushPullLine I.subschemeι M => z.app ⊤ x) hu
  have hu' : (nativePushPullLineUnit I.subschemeι M).app ⊤ x = p.app ⊤ (v.app ⊤ x) := by
    simpa only [Scheme.Modules.Hom.comp_app,ConcreteCategory.comp_apply] using h.symm
  exact ⟨x,hu'.trans hx⟩

end
end EPI.NativeProperPrincipalClosedLineLift
