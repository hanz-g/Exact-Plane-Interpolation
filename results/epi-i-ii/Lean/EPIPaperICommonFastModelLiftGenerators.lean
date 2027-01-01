import EPIPaperICommonFastModelPathFrames

/-! I, §7.2. Prescribe an exceptional frame after interpolation and remove the twist. -/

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
open TauCeti (tensorPow)
open CategoryTheory.Functor MonoidalCategory
variable (j : Y ⟶ X) {M N : X.Modules} {L : InvertibleSheaf X}

section
/-! I, §7.2. Lift prescribed sections on one side of a closed union. -/
/-- To lift any prescribed section on one side of a union, it suffices to
interpolate on the other side and lift sections of the union. -/
theorem lift_side (B : InvertibleSheaf X) (i : Y ⟶ X) (j : Z ⟶ X) (c : C ⟶ X)
    [IsClosedImmersion i] [IsClosedImmersion j] [IsClosedImmersion c]
    (k : c.ker = i.ker ⊓ j.ker)
    (r : Function.Surjective ((actualClosedLineRestriction
      (show i.ker ≤ i.ker ⊔ j.ker from le_sup_left) B.obj).app ⊤))
    (u : Function.Surjective ((nativePushPullLineUnit c B.obj).app ⊤)) :
    Function.Surjective ((nativePushPullLineUnit j B.obj).app ⊤) := by
  let P := i.ker ⊓ j.ker
  have e : c.ker = P.subschemeι.ker := k.trans (ker_subschemeι _).symm
  have h := unit_change e B.obj u
  apply unit_change (i:=j.ker.subschemeι) (ker_subschemeι _) B.obj
  intro y
  obtain ⟨x,hx⟩ := r ((actualClosedLineRestriction
    (show j.ker ≤ i.ker ⊔ j.ker from le_sup_right) B.obj).app ⊤ y)
  obtain ⟨z,_,hz⟩ := glue_pair B x y hx
  obtain ⟨s,hs⟩ := h z
  refine ⟨s,?_⟩
  rw [← actualClosedLineRestriction_unit (show P ≤ j.ker from inf_le_right) B.obj,
    Scheme.Modules.Hom.comp_app,ConcreteCategory.comp_apply,hs,hz]
end

section
/-! I, §7.2. Prescribe full sections on both trees by interpolating at four points. -/
variable [Y.Over (Spec (.of K))]
    [IsProper (Y ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (Y ↘ Spec (.of K))]
    [GeometricallyConnected (Y ↘ Spec (.of K))]
variable [X.Over (Spec (.of K))]

theorem prescribe_at_four (L : InvertibleSheaf X)
    (i : Y ⟶ X) (j : Z ⟶ X) (g : C ⟶ X)
    [IsClosedImmersion i] [IsClosedImmersion j] [IsClosedImmersion g]
    (k : g.ker = i.ker ⊓ j.ker)
    (z : Module.finrank K (Cohomology (InvertibleSheaf.trivial Y).obj 1) = 0)
    (q : Fin 4 → (Spec (.of K) ⟶ Y)) (hq : ∀ t, q t ≫ (Y ↘ Spec (.of K)) = 𝟙 _)
    (sep : Pairwise (fun t u => (q t).ker ⊔ (q u).ker = ⊤))
    (w : j.ker.comap i = ⨅ t, (q t).ker)
    (d : 3 ≤ (lineOn i L).eulerDegree K)
    (b : Subsingleton (Cohomology ((Scheme.Modules.pullback j).obj L.obj) 1))
    (u : Subsingleton (Cohomology ((Scheme.Modules.pullback g).obj L.obj) 1) →
      Function.Surjective ((nativePushPullLineUnit g L.obj).app ⊤)) :
    Function.Surjective ((nativePushPullLineUnit j L.obj).app ⊤) := by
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
  obtain ⟨a,w⟩ := four_interpolation z q hq sep f v (lineOn i L) d
  have r : Function.Surjective ((actualClosedLineRestriction
      (show i.ker ≤ i.ker ⊔ j.ker from le_sup_left) L.obj).app ⊤) :=
    restrict_closed L _ i rfl f t w
  exact lift_side L i j g k r (u (gluing_vanishing K L i j g k a b r))
end

section
/-! I, §7.2. Extend a generating section from the exceptional locus after a harmless twist. -/
theorem extend_frame (B : InvertibleSheaf X)
    (j : Z ⟶ X) (e : LineBundleClass.pullback j (LineBundleClass.mk B) = 1)
    (u : Function.Surjective ((nativePushPullLineUnit j B.obj).app ⊤))
    (A : X.Opens) (h : j ⁻¹ᵁ A = ⊤) :
    ∃ U : X.Opens, U ≤ A ∧ j ⁻¹ᵁ U = ⊤ ∧
      LineBundleClass.pullback U.ι (LineBundleClass.mk B) = 1 := by
  obtain ⟨y,p⟩ := (frame_iff B _).mp e
  obtain ⟨s,rfl⟩ := u y
  rw [unit_locus] at p
  let U := A ⊓ B.obj.nonvanishingLocus s
  refine ⟨U,inf_le_left,?_,(frame_iff B _).mpr ⟨(nativePushPullLineUnit U.ι B.obj).app ⊤ s,?_⟩⟩
  · unfold U
    rw [Scheme.Hom.preimage_inf,h,p,inf_top_eq]
  rw [unit_locus]
  exact top_unique fun x _ => x.property.2

theorem extend_times_trivial (T : LineBundleClass X) (B : InvertibleSheaf X)
    (D : LineBundleClass X) (m : LineBundleClass.mk B = T * D)
    (j : Z ⟶ X) (t : LineBundleClass.pullback j T = 1)
    (u : Function.Surjective ((nativePushPullLineUnit j B.obj).app ⊤))
    (A : X.Opens) (h : j ⁻¹ᵁ A = ⊤)
    (d : ∀ (Y : Scheme.{u}) (f : Y ⟶ X), f ⁻¹ᵁ A = ⊤ → LineBundleClass.pullback f D = 1) :
    ∃ U : X.Opens, U ≤ A ∧ j ⁻¹ᵁ U = ⊤ ∧ LineBundleClass.pullback U.ι T = 1 := by
  have e : LineBundleClass.pullback j (LineBundleClass.mk B) = 1 := by
    rw [m,LineBundleClass.pullback_mul,t,d _ _ h,one_mul]
  obtain ⟨U,a,b,w⟩ := extend_frame B j e u A h
  rw [m,LineBundleClass.pullback_mul,d _ U.ι (top_unique fun x _ => a x.property),mul_one] at w
  exact ⟨U,a,b,w⟩
end

section
/-! I, §7.2. The marked pole twist restricts trivially off its support. -/
theorem pole_off (b : I.IsEffectiveCartier) (n : ℕ) (i : Y ⟶ X)
    (m : i ⁻¹ᵁ I.support.compl = ⊤) :
    LineBundleClass.pullback i (LineBundleClass.mk (poleLine b n)) = 1 := by
  have e : I.comap i = ⊤ := (comap_eq_top_iff _ _).mpr m
  have v : (I.comap i).IsEffectiveCartier := e ▸ isEffectiveCartier_top Y
  have h {D : Y.IdealSheafData} (p : D.IsEffectiveCartier) (w : D = ⊤) :
      LineBundleClass.mk p.toInvertibleSheaf = 1 := by
    subst D
    exact mk_toInvertibleSheaf_top
  rw [pullback_mk]
  change LineBundleClass.mk (lineOn i (poleLine b n)) = 1
  rw [pole_restriction,lineOn,← LineBundleClass.pullback_mk]
  change LineBundleClass.pullback i (LineBundleClass.mk b.toInvertibleSheaf)⁻¹ ^ n = 1
  rw [LineBundleClass.pullback_inv,b.pullback_mk_toInvertibleSheaf v,h v e,inv_one,one_pow]
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
