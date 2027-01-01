import BiranIIJointOrdinaryIsolatedMark
import EPI.SeamRadialChartSmooth

/-! Blowing up any finite set of distinct rational points preserves smoothness of a separated surface. -/
namespace BiranII.JointOrdinary
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u w
variable {k : Type u} [Field k] {X Y : Scheme.{u}}
variable {ι : Type w} [Fintype ι]
variable (π : Y ⟶ Spec (.of k)) [IsSeparated π]
variable (p : ι → (Spec (.of k) ⟶ Y))
variable (hp : ∀ i, p i ≫ π = 𝟙 (Spec (.of k)))
variable (inj : Function.Injective (fun i => p i (⊥ : PrimeSpectrum k)))

include hp inj

theorem smooth_marks [SmoothOfRelativeDimension 2 π] :
    SmoothOfRelativeDimension 2 ((⨅ i, (p i).ker).blowupToBase ≫ π) := by
  let I := ⨅ i, (p i).ker
  let β := I.blowupToBase
  have hLocal : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{u} 2) :=
    @HasRingHomProperty.instIsZariskiLocalAtSource (@SmoothOfRelativeDimension.{u} 2)
      (RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 2)) inferInstance
  apply @EPI.Incidence.Coble.RadialChart.by_points I.blowup _ _ hLocal (β ≫ π)
  intro x
  by_cases hx : β x ∈ I.support
  · change β x ∈ (↑(⨅ i, (p i).ker).support : Set Y) at hx
    rw [marked_support π p hp inj] at hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨A,alg,v,_,op,covers,_,avoid,_⟩ :=
      OriginalSurfaceMarkedCoordinateRoster.actual_original_surface_marked_pruned_coordinate_roster
        π p hp inj
    refine ⟨_,I.blowupMap (v i),inferInstance,?_,smooth_isolated π p hp inj i (v i) (avoid i)⟩
    change x ∈ (I.blowupMap (v i)).opensRange
    rw [opensRange_blowupMap]
    exact covers i hi
  · let V : I.blowup.Opens := (I.comap β).support.compl
    have hV : x ∈ V := by
      change x ∉ (I.comap β).support
      rw [support_comap]
      exact hx
    have _ : IsOpenImmersion (V.ι ≫ β) := I.isOpenImmersion_compl_support_ι_comp_blowupToBase
    refine ⟨_,V.ι,inferInstance,⟨⟨x,hV⟩,rfl⟩,?_⟩
    rw [← Category.assoc]
    exact inferInstanceAs (SmoothOfRelativeDimension (0+2) ((V.ι ≫ β) ≫ π))

end
end BiranII.JointOrdinary
