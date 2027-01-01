import EPIActualNativeNamedDualTensorIso
import EPIActualPullbackOpenFrame
import EPIThinProjTwistLocalFrame

/-! True cofinal rank-one frames for existing native module operations.
No monoidal coherence, flatness of the scheme arrow, or line-bundle
base-change wrapper is assumed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame
open scoped AlgebraicGeometry

namespace EPI.ActualNativeFrameTransport
universe u

/-- Frames on actual opens pull back along any scheme arrow. -/
theorem pullback_hasNativeCofinalFrames {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules)
    (hM : HasNativeCofinalFrames M) : HasNativeCofinalFrames ((pullback f).obj M) := by
  intro U x hx
  obtain ⟨T,_,hT,⟨e⟩⟩ := hM ⊤ (f x) (Opens.mem_top _)
  let V : X.Opens := f ⁻¹ᵁ T
  let E := EPI.ActualPullbackOpenFrame.pullbackOpenFrame f T M e
  exact ⟨V ⊓ U,inf_le_right,⟨(Scheme.Hom.mem_preimage f).mpr hT,hx⟩,
    ⟨restrictNativeFrame ((pullback f).obj M) (homOfLE inf_le_left) E⟩⟩

/-- Every regular principal affine neighbourhood gives cofinal
native frames for the same included ideal module. -/
theorem ideal_hasNativeCofinalFrames {X : Scheme.{u}} (I : X.IdealSheafData)
    (hI : ∀ x : X, ∃ V : X.affineOpens, x ∈ V.val ∧ ∃ a : Γ(X,V.val),
      IsRegular a ∧ I.ideal V = Ideal.span (Set.singleton a)) :
    HasNativeCofinalFrames I.sheaf := by
  intro U x hx
  obtain ⟨V,hV,a,ha,h⟩ := hI x
  exact ⟨V.val ⊓ U,inf_le_right,⟨hV,hx⟩,
    ⟨EPI.ActualIdealRegularFrame.generatorOpenIso I V a ha.left h _ inf_le_left⟩⟩

/-- A true degree-one cover gives cofinal frames of the actual Proj
twist, with the same standard-coordinate section in each chart. -/
theorem proj_hasNativeCofinalFrames {A : Type u} {σ : Type*} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] {G : ℕ → σ} [GradedRing G]
    {ι : Type*} (a : ι → A) (ha : ∀ i, a i ∈ G 1)
    (hcover : ⨆ i, Proj.basicOpen G (a i) = ⊤) (e : ℤ) :
    HasNativeCofinalFrames (Proj.twistingSheaf G e) := by
  intro U x hx
  have hmem : x ∈ ⨆ i, Proj.basicOpen G (a i) := hcover.ge (Opens.mem_top x)
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hmem
  let T := Proj.basicOpen G (a i)
  let E := Proj.twistingSheaf.epiThinChartIso (𝒜 := G) e (a i) (ha i)
  exact ⟨T ⊓ U,inf_le_right,⟨hi,hx⟩,
    ⟨restrictNativeFrame (Proj.twistingSheaf G e) (homOfLE inf_le_left) E⟩⟩

end EPI.ActualNativeFrameTransport
