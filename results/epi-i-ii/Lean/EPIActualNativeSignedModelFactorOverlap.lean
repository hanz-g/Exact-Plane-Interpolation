import EPIActualNativeSignedProjPulledFrameValue
import EPIActualNativePulledProjGeneratorLERatio

/-! Read the same two signed model factors on unequal native cells
and then on their honest common smaller open. Their scalar is the
pulled ordered homogeneous ratio, not an independently chosen unit. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualOpenDualFrame EPI.ActualNativePullbackSections
open EPI.ProjSignedHomogeneousShift
open scoped AlgebraicGeometry
set_option autoImplicit false

namespace EPI.ActualSignedProjPulledFrames
universe u v
variable {A : Type u} {σ : Type v} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (G : ℕ → σ) [GradedRing G]
variable {X : Scheme.{u}}

private abbrev P (p : X ⟶ Proj G) (n : ℤ) := (pullback p).obj (Proj.twistingSheaf G n)

abbrev nativeSignedModelFactorFrame (p : X ⟶ Proj G) (n : ℤ)
    {f : A} (hf : f ∈ G 1) (V : X.Opens) (hV : V ≤ p ⁻¹ᵁ Proj.basicOpen G f) :=
  restrictNativeFrame (P G p n) (homOfLE hV)
    (actualSignedProjPulledFrame G p (P G p n) n (Iso.refl _) hf (Proj.basicOpen G f) le_rfl)

abbrev nativeSignedModelFactorSection (p : X ⟶ Proj G) (n : ℤ)
    {f : A} (hf : f ∈ G 1) (V : X.Opens) (hV : V ≤ p ⁻¹ᵁ Proj.basicOpen G f) : Γ(P G p n,V) :=
  ambientCompatibleFrameSection (P G p n) V (nativeSignedModelFactorFrame G p n hf V hV)

/-- The true original signed pulled factor on a cell, read on a smaller
common open; the real restriction map is kept. -/
theorem actual_native_signed_model_factor_section_restrict (p : X ⟶ Proj G) (n : ℤ)
    {f : A} (hf : f ∈ G 1) (V : X.Opens) (hV : V ≤ p ⁻¹ᵁ Proj.basicOpen G f)
    (T : X.Opens) (hT : T ≤ V) :
    (P G p n).presheaf.map (homOfLE hT).op (nativeSignedModelFactorSection G p n hf V hV) =
    actualNativePullSectionLE p (Proj.twistingSheaf G n) (Proj.basicOpen G f) T (hT.trans hV)
      (Proj.twistingSheaf.epiThinChartGenerator n f hf (Proj.basicOpen G f) le_rfl) := by
  let M : (Proj G).Modules := Proj.twistingSheaf G n
  let s := Proj.twistingSheaf.epiThinChartGenerator n f hf (Proj.basicOpen G f) le_rfl
  exact (congrArg ((P G p n).presheaf.map (homOfLE hT).op).hom
    (actual_signed_Proj_pulled_frame_ambient_section_on_subopen G p n hf (Proj.basicOpen G f) le_rfl V hV)).trans
    (actualNativePullSectionLE_restrict_source p M (Proj.basicOpen G f) hV hT s)

def nativeProjectedSignedRatioUnit (p : X ⟶ Proj G) {f g : A} (hf : f ∈ G 1) (hg : g ∈ G 1)
    (U : (Proj G).Opens) (hF : U ≤ Proj.basicOpen G f) (hG : U ≤ Proj.basicOpen G g)
    (T : X.Opens) (hT : T ≤ p ⁻¹ᵁ U) : (Γ(X,T))ˣ :=
  Units.map (p.appLE U T hT).hom.toMonoidHom (signedOrderedRatioUnit G hf hg U hF hG)

theorem actual_native_signed_model_factor_overlap (p : X ⟶ Proj G) (n : ℤ)
    {f g : A} (hf : f ∈ G 1) (hg : g ∈ G 1)
    (V₀ V₁ : X.Opens) (hv₀ : V₀ ≤ p ⁻¹ᵁ Proj.basicOpen G f) (hv₁ : V₁ ≤ p ⁻¹ᵁ Proj.basicOpen G g)
    (U : (Proj G).Opens) (hF : U ≤ Proj.basicOpen G f) (hG : U ≤ Proj.basicOpen G g)
    (T : X.Opens) (t₀ : T ≤ V₀) (t₁ : T ≤ V₁) (hT : T ≤ p ⁻¹ᵁ U) :
    (P G p n).presheaf.map (homOfLE t₁).op (nativeSignedModelFactorSection G p n hg V₁ hv₁) =
      (↑(nativeProjectedSignedRatioUnit G p hf hg U hF hG T hT ^ n) : Γ(X,T)) •
        (P G p n).presheaf.map (homOfLE t₀).op (nativeSignedModelFactorSection G p n hf V₀ hv₀) := by
  let r := (p.appLE U T hT).hom.toMonoidHom
  let u := signedOrderedRatioUnit G hf hg U hF hG
  have H : p.appLE U T hT (↑(u^n) : Γ(Proj G,U)) = (↑((Units.map r u)^n) : Γ(X,T)) :=
    congrArg (fun z : (Γ(X,T))ˣ => (↑z : Γ(X,T))) (map_zpow (Units.map r) u n)
  have q₀ := actual_native_signed_model_factor_section_restrict G p n hf V₀ hv₀ T t₀
  have q₁ := actual_native_signed_model_factor_section_restrict G p n hg V₁ hv₁ T t₁
  have q := actual_native_pull_signed_Proj_generator_LE_ratio G p n hf hg U hF hG T hT
  exact q₁.trans (q.trans ((congrArg (fun x : Γ(X,T) => x •
    actualNativePullSectionLE p (Proj.twistingSheaf G n) (Proj.basicOpen G f) T (t₀.trans hv₀)
      (Proj.twistingSheaf.epiThinChartGenerator n f hf (Proj.basicOpen G f) le_rfl)) H).trans
    (congrArg ((↑((Units.map r u)^n) : Γ(X,T)) • ·) q₀.symm)))

/-- On a fixed binary axis the two smaller-cell sections genuinely
restrict to the same section on their common open. -/
theorem actual_native_signed_model_factor_same_axis (p : X ⟶ Proj G) (n : ℤ)
    {f : A} (hf : f ∈ G 1) (V₀ V₁ : X.Opens)
    (hv₀ : V₀ ≤ p ⁻¹ᵁ Proj.basicOpen G f) (hv₁ : V₁ ≤ p ⁻¹ᵁ Proj.basicOpen G f)
    (T : X.Opens) (t₀ : T ≤ V₀) (t₁ : T ≤ V₁) :
    (P G p n).presheaf.map (homOfLE t₁).op (nativeSignedModelFactorSection G p n hf V₁ hv₁) =
      (P G p n).presheaf.map (homOfLE t₀).op (nativeSignedModelFactorSection G p n hf V₀ hv₀) :=
  (actual_native_signed_model_factor_section_restrict G p n hf V₁ hv₁ T t₁).trans
    (actual_native_signed_model_factor_section_restrict G p n hf V₀ hv₀ T t₀).symm

end EPI.ActualSignedProjPulledFrames
