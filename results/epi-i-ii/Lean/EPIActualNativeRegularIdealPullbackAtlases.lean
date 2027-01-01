import EPIActualNativeRegularIdealPullback

/-! The cofinal regular affine atlas choice is generic in the two
actual schemes, so native consumers never unfold their atlas models. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.IdealSheafData
open scoped AlgebraicGeometry

namespace EPI.ActualNativeRegularIdealPullback
universe u

/-- Choose a smaller affine test open in a regular-principal chart.
The only flatness here is a restriction of affine opens. -/
theorem regularPrincipal_affine_shrink {X : Scheme.{u}} (I : X.IdealSheafData)
    (U V : X.affineOpens) (hVU : V.val ≤ U.val)
    (a : Γ(X,U.val)) (ha : IsSMulRegular Γ(X,U.val) a)
    (hI : I.ideal U = Ideal.span (Set.singleton a)) :
    ∃ b : Γ(X,V.val), IsRegular b ∧ b ∈ I.ideal V := by
  let f := 𝟙 X
  have e : V.val ≤ f ⁻¹ᵁ U.val := hVU
  let q := f.appLE U.val V.val e
  let _ := q.hom.toAlgebra
  have : Module.Flat Γ(X,U.val) Γ(X,V.val) := f.flat_appLE U.property V.property e
  let b := q a
  have hb : IsSMulRegular Γ(X,V.val) b := by
    simpa only [RingHom.algebraMap_toAlgebra] using ha.of_flat (S := Γ(X,V.val))
  have hP : I.ideal V = Ideal.span (Set.singleton b) := by
    let r := X.presheaf.map (homOfLE hVU).op
    have hEq : r a = b := rfl
    exact (I.map_ideal hVU).symm.trans ((congrArg (Ideal.map r.hom) hI).trans
      ((Ideal.map_span r.hom _).trans (congrArg Ideal.span
        ((Set.image_singleton (f := r.hom) (a := a)).trans (congrArg Set.singleton hEq)))))
  refine ⟨b,(Commute.isRegular_iff (fun r => mul_comm b r)).mpr hb,?_⟩
  rw [hP]
  exact Ideal.subset_span (Set.mem_singleton b)


abbrev RegularPrincipalAroundEveryPoint {X : Scheme.{u}} (I : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ U : X.affineOpens, x ∈ U.val ∧
    ∃ a : Γ(X,U.val), IsRegular a ∧ I.ideal U = Ideal.span (Set.singleton a)

/-- Every smaller neighbourhood contains an affine neighbourhood
with an actual regular element of the given ideal. -/
theorem cofinal_regular_ideal_members {X : Scheme.{u}} (I : X.IdealSheafData)
    (hI : RegularPrincipalAroundEveryPoint I) {T : X.Opens} (x : T) :
    ∃ (V : X.affineOpens) (_ : V.val ≤ T), x.val ∈ V.val ∧
      ∃ b : Γ(X,V.val), IsRegular b ∧ b ∈ I.ideal V := by
  obtain ⟨W,hW,a,ha,hP⟩ := hI x.val
  have hx : x.val ∈ T ⊓ W.val := ⟨x.property,hW⟩
  obtain ⟨V,hVa,hV,hVT⟩ := exists_isAffineOpen_mem_and_subset hx
  let V' : X.affineOpens := ⟨V,hVa⟩
  exact ⟨V',hVT.trans inf_le_left,hV,
    regularPrincipal_affine_shrink I W V' (hVT.trans inf_le_right) a ha.left hP⟩

abbrev ActualRegularPullbackChartPairs {X Y : Scheme.{u}} (f : X ⟶ Y) (I : Y.IdealSheafData) : Prop :=
  ∀ (T : X.Opens) (x : T), ∃ (U : Y.affineOpens) (V : X.affineOpens) (_ : V.val ≤ T),
    x.val ∈ V.val ∧ V.val ≤ f ⁻¹ᵁ U.val ∧
    ∃ (a : Γ(Y,U.val)) (b : Γ(X,V.val)),
      IsRegular a ∧ I.ideal U = Ideal.span (Set.singleton a) ∧
      IsRegular b ∧ b ∈ (I.comap f).ideal V

theorem regular_pullback_chart_pairs {X Y : Scheme.{u}} (f : X ⟶ Y) (I : Y.IdealSheafData)
    (hI : RegularPrincipalAroundEveryPoint I)
    (hR : RegularPrincipalAroundEveryPoint (I.comap f)) :
    ActualRegularPullbackChartPairs f I := by
  intro T x
  obtain ⟨U,hu,a,ha,he⟩ := hI (f x.val)
  let Q := T ⊓ (f ⁻¹ᵁ U.val)
  let y : Q := ⟨x.val,⟨x.property,(Scheme.Hom.mem_preimage f).mpr hu⟩⟩
  obtain ⟨V,hVQ,hV,b,hb,hbI⟩ := cofinal_regular_ideal_members (I.comap f) hR y
  exact ⟨U,V,hVQ.trans inf_le_left,hV,hVQ.trans inf_le_right,a,b,ha,he,hb,hbI⟩

theorem exists_native_pullback_regular_ideal_iso_of_atlases
    {X Y : Scheme.{u}} (f : X ⟶ Y) (I : Y.IdealSheafData) (D : X.IdealSheafData)
    (hD : I.comap f = D) (hI : RegularPrincipalAroundEveryPoint I)
    (hR : RegularPrincipalAroundEveryPoint D) :
    ∃ e : (pullback f).obj I.sheaf ≅ D.sheaf,
      e.hom ≫ D.sheafι = nativePulledIncludedIdeal f I := by
  subst D
  exact exists_native_pullback_regular_ideal_iso f I (regular_pullback_chart_pairs f I hI hR)

end EPI.ActualNativeRegularIdealPullback
