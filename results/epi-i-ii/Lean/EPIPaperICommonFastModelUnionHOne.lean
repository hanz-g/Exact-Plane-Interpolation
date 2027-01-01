import EPIPaperICommonFastModelTraceInterpolation

/-! I, §7.1. Vanishing for the actual closed union using the root evaluation in Mayer–Vietoris. -/

namespace EPI.Incidence.Coble.AlgebraicGerm.FastModel
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.ActualNormalConnecting
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TwoWeights.BinaryFrame
universe u
variable {K : Type u} [Field K]
open Scheme.Modules CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)
open BiranII.NativeClosedLineDiagram BiranII.NativeClosedLineSourceIso
open EPI.NativeBinaryClosedUnionHOne
variable {X Y Z C S : Scheme.{u}} {I J : X.IdealSheafData}

section
/-! I, §7.1. Cohomology and actual evaluation on a closed subscheme in any of its parametrizations. -/
theorem image_vanishing (i : Y ⟶ X) [IsClosedImmersion i] (k : i.ker = I) (M : X.Modules)
    [M.IsQuasicoherent] :
    Subsingleton (Cohomology (nativePushPullLine I.subschemeι M) 1) ↔
      Subsingleton (Cohomology ((Scheme.Modules.pullback i).obj M) 1) := by
  obtain ⟨e,_⟩ := compare_images I.subschemeι i ((ker_subschemeι I).trans k.symm) M
  let N := (Scheme.Modules.pullback i).obj M
  let t : Cohomology (nativePushPullLine i M) 1 ≃+ Cohomology N 1 :=
    (cohomologyPushforwardIso i N 1).addCommGroupIsoToAddEquiv
  refine (Scheme.Modules.subsingleton_cohomology_congr e 1).trans ?_
  exact ⟨fun a => t.symm.injective.subsingleton,fun a => t.injective.subsingleton⟩

theorem inside_surjection (g : Y ⟶ X) (f : Z ⟶ Y) (j : Z ⟶ X)
    (hj : f ≫ g = j) (M : X.Modules)
    (h : Function.Surjective
      ((nativePushPullLineUnit f ((Scheme.Modules.pullback g).obj M)).app ⊤)) :
    Function.Surjective ((nativePushPullLineRestrictionOfTriangle g f j hj M).app ⊤) := by
  subst j
  let A := (Scheme.Modules.pullback g).obj M
  let B := (Scheme.Modules.pullback f).obj A
  let v := (Scheme.Modules.pushforward g).map (nativePushPullLineUnit f A)
  let c := (pushforwardComp f g).hom.app B
  let d := (Scheme.Modules.pushforward (f ≫ g)).map ((pullbackComp f g).hom.app M)
  have hv : Function.Surjective (v.app ⊤) := by
    change Function.Surjective ((nativePushPullLineUnit f A).app (g ⁻¹ᵁ (⊤ : X.Opens)))
    rw [g.preimage_top]
    exact h
  have hc := (ConcreteCategory.bijective_of_isIso (c.app ⊤)).surjective
  have hd := (ConcreteCategory.bijective_of_isIso (d.app ⊤)).surjective
  change Function.Surjective ((v ≫ c ≫ d).app ⊤)
  simpa only [Scheme.Modules.Hom.comp_app,ConcreteCategory.coe_comp] using (hd.comp hc).comp hv
end

section
/-! I, §7.1. Use the scheme-theoretic union exact sequence with surjective restriction from the root. -/
open EPI.ActualOpenDualFrame BiranII.NativeClosedIdealLineExact

theorem restrict_closed (L : InvertibleSheaf X) (a : I ≤ J)
    (i : Y ⟶ X) [IsClosedImmersion i] (k : i.ker = I)
    (f : J.subscheme ⟶ Y) (e : f ≫ i = J.subschemeι)
    (u : Function.Surjective
      ((nativePushPullLineUnit f ((Scheme.Modules.pullback i).obj L.obj)).app ⊤)) :
    Function.Surjective ((actualClosedLineRestriction a L.obj).app ⊤) := by
  have m : HasNativeCofinalFrames L.obj := by
    intro U x hx
    obtain ⟨V,_,hxV,hVU,hV⟩ := Scheme.Modules.exists_isAffineOpen_mem_trivialization_le L.obj hx
    exact ⟨V,hVU,hxV,hV⟩
  obtain ⟨_,z⟩ := actual_native_closed_ideal_line_shortExact I L.obj m
  let : Epi (nativePushPullLineUnit I.subschemeι L.obj) := z.epi_g
  obtain ⟨c,w⟩ := compare_images I.subschemeι i ((ker_subschemeι I).trans k.symm) L.obj
  have eq : actualClosedLineRestriction a L.obj =
      c.hom ≫ nativePushPullLineRestrictionOfTriangle i f J.subschemeι e L.obj := by
    rw [← cancel_epi (nativePushPullLineUnit I.subschemeι L.obj),actualClosedLineRestriction_unit,
      ← Category.assoc,w,nativePushPullLineRestrictionOfTriangle_unit]
  rw [eq]
  have ct := (ConcreteCategory.bijective_of_isIso (c.hom.app ⊤)).surjective
  simpa only [Scheme.Modules.Hom.comp_app,ConcreteCategory.coe_comp] using
    (inside_surjection _ _ _ e _ u).comp ct

theorem gluing_vanishing (K : Type u) [Field K] [X.Over (Spec (.of K))]
    (L : InvertibleSheaf X)
    (i : Y ⟶ X) (j : Z ⟶ X) (g : C ⟶ X)
    [IsClosedImmersion i] [IsClosedImmersion j] [IsClosedImmersion g]
    (k : g.ker = i.ker ⊓ j.ker)
    (a : Subsingleton (Cohomology ((Scheme.Modules.pullback i).obj L.obj) 1))
    (b : Subsingleton (Cohomology ((Scheme.Modules.pullback j).obj L.obj) 1))
    (h : Function.Surjective ((actualClosedLineRestriction
      (show i.ker ≤ i.ker ⊔ j.ker from le_sup_left) L.obj).app ⊤)) :
    Subsingleton (Cohomology ((Scheme.Modules.pullback g).obj L.obj) 1) := by
  let E := (InvertibleSheaf.toFiniteLocallyFree X).obj L
  refine (image_vanishing g k L.obj).mp
    (actual_native_binary_closed_union_HOne_of_joint_section_sum K _ _ E
      ((image_vanishing i rfl L.obj).mpr a) ((image_vanishing j rfl L.obj).mpr b) ?_)
  intro y
  obtain ⟨x,t⟩ := h y
  refine ⟨(x,0),?_⟩
  simp only [map_zero,add_zero]
  exact t
end

section
/-! I, §7.1. Four-point interpolation kills the gluing obstruction for the actual invertible sheaf. -/
variable [Y.Over (Spec (.of K))]
    [IsProper (Y ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (Y ↘ Spec (.of K))]
    [GeometricallyConnected (Y ↘ Spec (.of K))]
variable [X.Over (Spec (.of K))]

theorem union_at_four (L : InvertibleSheaf X)
    (i : Y ⟶ X) (j : Z ⟶ X) (g : C ⟶ X)
    [IsClosedImmersion i] [IsClosedImmersion j] [IsClosedImmersion g]
    (k : g.ker = i.ker ⊓ j.ker)
    (z : Module.finrank K (Cohomology (InvertibleSheaf.trivial Y).obj 1) = 0)
    (q : Fin 4 → (Spec (.of K) ⟶ Y)) (hq : ∀ t, q t ≫ (Y ↘ Spec (.of K)) = 𝟙 _)
    (sep : Pairwise (fun t u => (q t).ker ⊔ (q u).ker = ⊤))
    (w : j.ker.comap i = ⨅ t, (q t).ker)
    (d : 3 ≤ (lineOn i L).eulerDegree K)
    (b : Subsingleton (Cohomology ((Scheme.Modules.pullback j).obj L.obj) 1)) :
    Subsingleton (Cohomology ((Scheme.Modules.pullback g).obj L.obj) 1) := by
  let B := i.ker ⊔ j.ker
  have p : i.ker ≤ B.subschemeι.ker := by rw [ker_subschemeι];exact le_sup_left
  let f := IsClosedImmersion.lift i B.subschemeι p
  have t : f ≫ i = B.subschemeι := IsClosedImmersion.lift_fac _ _ _
  have : IsClosedImmersion (f ≫ i) := by rw [t];infer_instance
  have : IsClosedImmersion f := IsClosedImmersion.of_comp f i
  have v : f.ker = ⨅ t, (q t).ker := by
    rw [← Scheme.Hom.comap_ker_comp_of_isClosedImmersion f i,t,ker_subschemeι]
    unfold B
    rw [comap_sup, (i.ker.le_ker_iff_comap_eq_bot i).mp le_rfl,bot_sup_eq,w]
  obtain ⟨a,u⟩ := four_interpolation z q hq sep f v (lineOn i L) d
  refine gluing_vanishing K L i j g k ?_ b (restrict_closed L _ i rfl f t ?_)
  · rw [← InvertibleSheaf.pullback_obj_obj i L]
    exact a
  rw [← InvertibleSheaf.pullback_obj_obj i L]
  exact u
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
