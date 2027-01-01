import BiranIINativeMarkedFatLineGround
import BiranIINativeWeightedTupleSectionsFinite
import BiranIINativeFiniteResidueMarkedPowerFinite

/-! The true closed mark Spec B with a local finite R-algebra B,
not the horizontal section Spec R. Its actual cofinal frame contains
the entire native mark; the literal thick ideal quotient is finite
over R by the finite-residue kernel-power theorem. The actual
collective CRT retains each vertical marked power. -/
namespace BiranII.NativeFiniteResidueMarkedFatLineFinite
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame BiranII.NativeMarkedFatPointAffineQuotient
open BiranII.NativePullbackTrivialOnFrame BiranII.NativeAffineFrameGround
open BiranII.NativeIsoGroundGlobalSections BiranII.NativePushforwardGlobalSectionsCokernel
open BiranII.NativeClosedLineDiagram BiranII.NativeWeightedTupleSectionsFinite
open BiranII.NativeFiniteResidueMarkedPowerFinite
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u v

theorem actual_native_finite_residue_marked_fat_line_ground
    (R A B : Type u) [CommRing R] [CommRing A] [CommRing B] [IsLocalRing B]
    [Algebra R A] [Algebra R B]
    {Y : Scheme.{u}} [Y.Over (Spec (CommRingCat.of R))]
    (m : Spec (CommRingCat.of B) ⟶ Y) [IsClosedImmersion m]
    (v : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion v]
    (hv : v ≫ (Y ↘ Spec (CommRingCat.of R)) =
      Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (r : A →ₐ[R] B) (hm : Spec.map (CommRingCat.ofHom r.toRingHom) ≫ v = m)
    (n : ℕ) (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀) :
    Nonempty (Γ(nativePushPullLine (m.ker^n).subschemeι D₀,⊤) ≃ₗ[R]
      (A ⧸ (RingHom.ker r.toRingHom)^n)) := by
  let J := m.ker^n
  let C := A ⧸ (RingHom.ker r.toRingHom)^n
  let X := Spec (CommRingCat.of C)
  let Z := J.subscheme
  let i : Z ⟶ Y := J.subschemeι
  let q : X ⟶ Spec (CommRingCat.of A) :=
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk ((RingHom.ker r.toRingHom)^n)))
  obtain ⟨b,hb⟩ := actual_native_marked_fat_point_affine_quotient
    (CommRingCat.ofHom r.toRingHom) m v hm n
  let _ : Z.Over (Spec (CommRingCat.of R)) := ⟨i ≫ (Y ↘ Spec (CommRingCat.of R))⟩
  let _ : X.Over (Spec (CommRingCat.of R)) :=
    ⟨Spec.map (CommRingCat.ofHom (algebraMap R C))⟩
  let _ : i.IsOver (Spec (CommRingCat.of R)) := ⟨rfl⟩
  have hGround : b.hom ≫ (i ≫ (Y ↘ Spec (CommRingCat.of R))) =
      Spec.map (CommRingCat.ofHom (algebraMap R C)) := by
    have hb' : b.hom ≫ i = q ≫ v := hb
    rw [← Category.assoc,hb',Category.assoc,hv,← Spec.map_comp,← CommRingCat.ofHom_comp]
  let _ : b.hom.IsOver (Spec (CommRingCat.of R)) := ⟨hGround⟩
  let x : Spec (CommRingCat.of B) := IsLocalRing.closedPoint B
  obtain ⟨U,_hU,hx,⟨e⟩⟩ := hD₀ ⊤ (m x) (TopologicalSpace.Opens.mem_top _)
  have hMark : Set.range m ⊆ Set.range U.ι := by
    rintro _ ⟨y,rfl⟩
    have hy : y ∈ m ⁻¹ᵁ U :=
      (IsLocalRing.specializes_closedPoint (R := B) y).mem_open (m ⁻¹ᵁ U).isOpen
        ((Scheme.Hom.mem_preimage m).mpr hx)
    exact ⟨⟨m y,(Scheme.Hom.mem_preimage m).mp hy⟩,rfl⟩
  have hR : Set.range i ⊆ Set.range m := by
    change Set.range J.subschemeι ⊆ _
    rw [Scheme.IdealSheafData.range_subschemeι]
    change ((m.ker^n).support : Set ↥Y) ⊆ Set.range m
    by_cases hn : n = 0
    · simp [hn,Scheme.IdealSheafData.one_eq_top,Scheme.IdealSheafData.support_top]
    · rw [Scheme.IdealSheafData.support_pow (m.ker) n hn,Scheme.Hom.support_ker,
        m.isClosedEmbedding.isClosed_range.closure_eq]
  have hRange : Set.range (b.hom ≫ i) ⊆ Set.range U.ι := by
    rintro _ ⟨z,rfl⟩
    exact hMark (hR ⟨b.hom z,(Scheme.Hom.comp_apply b.hom i z).symm⟩)
  let T := (pullback i).obj D₀
  let e₀ : (pullback (b.hom ≫ i)).obj D₀ ≅ SheafOfModules.unit X.ringCatSheaf :=
    actual_native_pullback_trivial_on_frame (b.hom ≫ i) U hRange D₀ e
  let e₁ := nativeActualPushforwardGlobalSectionsEquiv R i T
  let e₂ := nativeActualIsoPullbackGroundSections R b T
  let e₃ := nativeActualModuleIsoGroundSections R ((pullbackComp b.hom i).app D₀ ≪≫ e₀)
  let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let _ : Module Γ(X,⊤) Γ(O,⊤) :=
    (O.val.obj (Opposite.op (⊤ : X.Opens))).isModule
  let eTop : Γ(O,⊤) ≃ₗ[Γ(X,⊤)] Γ(X,⊤) := {
    toFun := fun z => z
    invFun := fun z => z
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  let e₄ := nativeActualAffineFrameGroundEquiv R C O eTop
  exact ⟨e₁.trans (e₂.trans (e₃.trans e₄))⟩

theorem actual_native_finite_residue_marked_fat_line_finite
    (R A B : Type u) [CommRing R] [CommRing A] [CommRing B] [IsLocalRing B]
    [Algebra R A] [Algebra R B]
    [Algebra.FiniteType R A] [Module.Finite R B] {Y : Scheme.{u}} [Y.Over (Spec (CommRingCat.of R))]
    (m : Spec (CommRingCat.of B) ⟶ Y) [IsClosedImmersion m]
    (v : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion v]
    (hv : v ≫ (Y ↘ Spec (CommRingCat.of R)) =
      Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (r : A →ₐ[R] B) (hm : Spec.map (CommRingCat.ofHom r.toRingHom) ≫ v = m)
    (n : ℕ) (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀) :
    Module.Finite R Γ(nativePushPullLine (m.ker^n).subschemeι D₀,⊤) := by
  obtain ⟨e⟩ := actual_native_finite_residue_marked_fat_line_ground R A B m v hv r hm n D₀ hD₀
  let _ : Module.Finite R (A ⧸ (RingHom.ker r.toRingHom)^n) :=
    actual_native_finite_residue_marked_power_finite R A B r n
  exact Module.Finite.equiv e.symm

theorem actual_native_finite_residue_marked_weighted_line_sections_finite
    (R B : Type u) [CommRing R] [CommRing B] [IsLocalRing B] [Algebra R B]
    [Module.Finite R B] {Y : Scheme.{u}}
    [Y.Over (Spec (CommRingCat.of R))]
    {ι : Type v} (s : Finset ι) (m : ι → (Spec (CommRingCat.of B) ⟶ Y))
    [∀ i, IsClosedImmersion (m i)]
    (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
    [∀ i, Algebra.FiniteType R (A i)]
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y) [∀ i, IsOpenImmersion (v i)]
    (hv : ∀ i, v i ≫ (Y ↘ Spec (CommRingCat.of R)) =
      Spec.map (CommRingCat.ofHom (algebraMap R (A i))))
    (r : ∀ i, A i →ₐ[R] B)
    (hm : ∀ i, Spec.map (CommRingCat.ofHom (r i).toRingHom) ≫ v i = m i)
    (hd : Pairwise (fun a b => Disjoint (((m a).ker).support : Set ↥Y)
      (((m b).ker).support : Set ↥Y)))
    (n : ι → ℕ) (K : Y.IdealSheafData) (hK : K = ∏ a ∈ s, (m a).ker ^ n a)
    (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀) :
    Module.Finite R Γ(nativePushPullLine K.subschemeι D₀,⊤) := by
  apply actual_native_weighted_tuple_sections_finite R s (fun i => (m i).ker)
    n K hK hd D₀ hD₀
  intro a
  exact actual_native_finite_residue_marked_fat_line_finite R (A a.val) B (m a.val) (v a.val)
    (hv a.val) (r a.val) (hm a.val) (n a.val) D₀ hD₀

end
end BiranII.NativeFiniteResidueMarkedFatLineFinite
