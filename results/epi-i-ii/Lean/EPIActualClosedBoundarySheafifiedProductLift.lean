import EPIActualClosedBoundaryFrameProduct
import EPIActualNativeNamedDualTensorIso

/-! Factor an actual morphism killed on a closed subscheme through the
sheafified genuine ideal product in its original codomain. This is the
old-side seam kernel step, not an assertion of a substitute family. -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame EPI.SchemeActualIdealTimesModule
open scoped AlgebraicGeometry

namespace EPI.ActualClosedBoundary
universe u
variable {Y : Scheme.{u}}

/-- Actual pulled-zero morphisms have image in the actual sheafified
ideal product, as tested on cofinal framed opens. -/
theorem pulled_zero_image_mem_actual_sheafified_product (I : Y.IdealSheafData)
    {A B : Y.Modules} (hB : HasNativeCofinalFrames B) (a : A ⟶ B)
    (ha : (pullback I.subschemeι).map a = 0) (U : Y.Opens) (s : Γ(A,U)) :
    Scheme.Modules.Hom.app (X := Y) a U s ∈
      (idealTimesModule I B).toSubmodule.obj (op U) := by
  let N := sectionProductPresheaf I B
  let t : Γ(B,U) := Scheme.Modules.Hom.app (X := Y) a U s
  let S : Sieve U := N.toSubfunctor.sieveOfSection t
  have hS : S ∈ Opens.grothendieckTopology Y U := by
    intro x hx
    obtain ⟨V,hVU,hxV,⟨e⟩⟩ := hB U x hx
    let f : V ⟶ U := homOfLE hVU
    refine ⟨V,f,?_,hxV⟩
    change B.presheaf.map f.op t ∈ N.obj (op V)
    have hLoc : Scheme.Modules.Hom.app (X := Y) a V (A.presheaf.map f.op s) ∈ N.obj (op V) :=
      Submodule.subset_span (pulled_zero_value_mem_actual_product I a ha V e (A.presheaf.map f.op s))
    have hnat : Scheme.Modules.Hom.app (X := Y) a V (A.presheaf.map f.op s) =
        B.presheaf.map f.op t :=
      ConcreteCategory.congr_hom (a.mapPresheaf.naturality f.op) s
    exact hnat ▸ hLoc
  exact N.mem_sheafify_iff.mpr ⟨S,hS,fun _ _ hf => hf⟩

/-- The lift goes into the actual product sheaf, and its composite with
the actual inclusion in the ambient module is the original map. -/
theorem exists_factor_actual_product_of_pullback_zero (I : Y.IdealSheafData)
    {A B : Y.Modules} (hB : HasNativeCofinalFrames B) (a : A ⟶ B)
    (ha : (pullback I.subschemeι).map a = 0) :
    ∃ b : A ⟶ (idealTimesModule I B).toSheafOfModules, b ≫ inclusion I B = a := by
  have hm : ∀ (U : Y.Opensᵒᵖ) (s : A.val.obj U),
      a.val.app U s ∈ (idealTimesModule I B).toSubmodule.obj U := by
    intro U s
    exact pulled_zero_image_mem_actual_sheafified_product I hB a ha U.unop s
  exact ⟨(idealTimesModule I B).lift a hm,(idealTimesModule I B).lift_ι a hm⟩

end EPI.ActualClosedBoundary
