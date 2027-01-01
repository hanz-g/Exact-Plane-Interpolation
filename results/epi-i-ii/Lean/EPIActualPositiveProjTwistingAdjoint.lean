import EPIActualPositiveAdjointChartFrames
import EPIActualNativeFramedIsoDescent
import EPIActualNativeFrameTransport

/-! The official Proj twisting arrow in nonnegative degree is an iso
on every true degree-one chart and smaller open; glue on a degree-one cover. -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualNativeAdjointFrames
open scoped AlgebraicGeometry

namespace AlgebraicGeometry.Proj
universe u v
variable {A B σ τ : Type u} [CommRing A] [CommRing B]
  [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
  {G : ℕ → σ} {H : ℕ → τ} [GradedRing G] [GradedRing H]
variable (p : G →+*ᵍ H) (hp : HomogeneousIdeal.irrelevant H ≤ (HomogeneousIdeal.irrelevant G).map p)

/-- The literal native adjoint of the official map, with no change
of the ring morphism, twisting module, or projective chart. -/
abbrev actualPositiveTwistingArrow (n : ℕ) :
    (pullback (Proj.map p hp)).obj (twistingSheaf G (n : ℤ)) ⟶ twistingSheaf H (n : ℤ) :=
  ((pullbackPushforwardAdjunction (Proj.map p hp)).homEquiv
    (twistingSheaf G (n : ℤ)) (twistingSheaf H (n : ℤ))).symm (twistingSheafMap p hp (n : ℤ))

theorem actual_positive_twisting_arrow_isIso_on_degree_one
    (n : ℕ) (s : A) (hs : s ∈ G 1) (V : (Proj H).Opens)
    (hV : V ≤ Proj.map p hp ⁻¹ᵁ basicOpen G s) :
    IsIso ((restrictFunctor V.ι).map (actualPositiveTwistingArrow p hp n)) := by
  let U := basicOpen G s
  let f := Proj.map p hp
  let M := twistingSheaf G (n : ℤ)
  let N := twistingSheaf H (n : ℤ)
  let P := twistingSheafMap p hp (n : ℤ)
  have hs₀ : p s ∈ H 1 := p.map_mem hs
  have hV₀ : V ≤ basicOpen H (p s) := hV.trans (Proj.map_preimage_basicOpen p hp s).le
  let a : G n := ⟨s^n, by simpa using SetLike.pow_mem_graded n hs⟩
  let b : H n := ⟨(p s)^n, by simpa using SetLike.pow_mem_graded n hs₀⟩
  let r := toTwistingSheaf G (rfl : (n : ℤ) = (n : ℤ)) ⊤ a
  let r₀ := toTwistingSheaf H (rfl : (n : ℤ) = (n : ℤ)) ⊤ b
  have hPow : (⟨p a, Graded.map_mem p a.property⟩ : H n) = b :=
    Subtype.ext (map_pow p s n)
  have hRead : Scheme.Modules.Hom.app (X := Proj G) P ⊤ r = r₀ :=
    (twistingSheafMap_app_toTwistingSheaf p hp ⊤ (rfl : (n : ℤ) = (n : ℤ)) a).trans
      (congrArg (toTwistingSheaf H (rfl : (n : ℤ) = (n : ℤ)) (f ⁻¹ᵁ ⊤)) hPow)
  have hIn : IsIso ((restrictFunctor U.ι).map (M.unitHomEquivTop.symm r)) :=
    actual_positive_chart_global_power_unit_isIso n s hs U le_rfl
  have hOut : IsIso ((restrictFunctor V.ι).map (N.unitHomEquivTop.symm r₀)) :=
    actual_positive_chart_global_power_unit_isIso n (p s) hs₀ V hV₀
  exact actual_native_adjoint_isIso_on_framed_smaller_open f P r r₀ hRead U V hV hIn hOut

theorem actual_positive_twisting_arrow_isIso_of_degree_one_cover
    {ι : Type v} (n : ℕ) (s : ι → A) (hs : ∀ i, s i ∈ G 1)
    (hCover : (⨆ i, basicOpen G (s i)) = ⊤) :
    IsIso (actualPositiveTwistingArrow p hp n) := by
  let f := Proj.map p hp
  let U (i : ι) := basicOpen G (s i)
  let W (i : ι) := f ⁻¹ᵁ U i
  have hW : (⨆ i, W i) = ⊤ :=
    (Scheme.Hom.preimage_iSup f U).symm.trans
      ((congrArg (fun V : (Proj G).Opens => f ⁻¹ᵁ V) hCover).trans (Scheme.Hom.preimage_top f))
  apply actual_native_isIso_of_cofinal_framed_restrictions
  intro T x
  have hx : x.val ∈ ⨆ i, W i := hW.ge (Opens.mem_top _)
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hx
  let V := T ⊓ W i
  have hV : V ≤ f ⁻¹ᵁ U i := inf_le_right
  have hV₀ : V ≤ basicOpen H (p (s i)) :=
    hV.trans (Proj.map_preimage_basicOpen p hp (s i)).le
  have hq : p (s i) ∈ H 1 := p.map_mem (hs i)
  let c := twistingSheaf.epiThinChartIso (n : ℤ) (p (s i)) hq
  let e := restrictNativeFrame (twistingSheaf H (n : ℤ)) (homOfLE hV₀) c
  exact ⟨V,homOfLE inf_le_left,⟨x.property,hi⟩,
    actual_positive_twisting_arrow_isIso_on_degree_one p hp n (s i) (hs i) V hV,⟨e⟩⟩

end AlgebraicGeometry.Proj
