import BiranIINativeMarkedFatLineGround
import BiranIINativeWeightedTupleSectionsFinite
import BiranIINativeSplitMarkedPowerFinite

/-! Actual native fat-section line over a local coefficient ring, not
just a rational point over a field. A frame at the image of the closed
point contains the entire marked section since every point specializes
to that closed point. The literal scheme cut is the same ker(r)^n
affine quotient. Actual CRT over the local ring preserves all marks. -/
namespace BiranII.NativeLocalMarkedFatLineFinite
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame BiranII.NativeMarkedFatPointAffineQuotient
open BiranII.NativePullbackTrivialOnFrame BiranII.NativeAffineFrameGround
open BiranII.NativeIsoGroundGlobalSections BiranII.NativePushforwardGlobalSectionsCokernel
open BiranII.NativeClosedLineDiagram BiranII.NativeWeightedTupleSectionsFinite
open BiranII.NativeSplitMarkedPowerFinite
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u v

theorem actual_native_local_marked_fat_line_ground
    (k A : Type u) [CommRing k] [IsLocalRing k] [CommRing A] [Algebra k A]
    {Y : Scheme.{u}} [Y.Over (Spec (CommRingCat.of k))]
    (m : Spec (CommRingCat.of k) ⟶ Y) [IsClosedImmersion m]
    (v : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion v]
    (hv : v ≫ (Y ↘ Spec (CommRingCat.of k)) =
      Spec.map (CommRingCat.ofHom (algebraMap k A)))
    (r : A →ₐ[k] k) (hm : Spec.map (CommRingCat.ofHom r.toRingHom) ≫ v = m)
    (n : ℕ) (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀) :
    Nonempty (Γ(nativePushPullLine (m.ker^n).subschemeι D₀,⊤) ≃ₗ[k]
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
  let _ : Z.Over (Spec (CommRingCat.of k)) := ⟨i ≫ (Y ↘ Spec (CommRingCat.of k))⟩
  let _ : X.Over (Spec (CommRingCat.of k)) :=
    ⟨Spec.map (CommRingCat.ofHom (algebraMap k C))⟩
  let _ : i.IsOver (Spec (CommRingCat.of k)) := ⟨rfl⟩
  have hGround : b.hom ≫ (i ≫ (Y ↘ Spec (CommRingCat.of k))) =
      Spec.map (CommRingCat.ofHom (algebraMap k C)) := by
    have hb' : b.hom ≫ i = q ≫ v := hb
    rw [← Category.assoc,hb',Category.assoc,hv,← Spec.map_comp,← CommRingCat.ofHom_comp]
  let _ : b.hom.IsOver (Spec (CommRingCat.of k)) := ⟨hGround⟩
  let x : Spec (CommRingCat.of k) := IsLocalRing.closedPoint k
  obtain ⟨U,_hU,hx,⟨e⟩⟩ := hD₀ ⊤ (m x) (TopologicalSpace.Opens.mem_top _)
  have hMark : Set.range m ⊆ Set.range U.ι := by
    rintro _ ⟨y,rfl⟩
    have hy : y ∈ m ⁻¹ᵁ U :=
      (IsLocalRing.specializes_closedPoint (R := k) y).mem_open (m ⁻¹ᵁ U).isOpen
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
  let e₁ := nativeActualPushforwardGlobalSectionsEquiv k i T
  let e₂ := nativeActualIsoPullbackGroundSections k b T
  let e₃ := nativeActualModuleIsoGroundSections k ((pullbackComp b.hom i).app D₀ ≪≫ e₀)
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
  let e₄ := nativeActualAffineFrameGroundEquiv k C O eTop
  exact ⟨e₁.trans (e₂.trans (e₃.trans e₄))⟩

theorem actual_native_local_marked_fat_line_finite
    (k A : Type u) [CommRing k] [IsLocalRing k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] {Y : Scheme.{u}} [Y.Over (Spec (CommRingCat.of k))]
    (m : Spec (CommRingCat.of k) ⟶ Y) [IsClosedImmersion m]
    (v : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion v]
    (hv : v ≫ (Y ↘ Spec (CommRingCat.of k)) =
      Spec.map (CommRingCat.ofHom (algebraMap k A)))
    (r : A →ₐ[k] k) (hm : Spec.map (CommRingCat.ofHom r.toRingHom) ≫ v = m)
    (n : ℕ) (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀) :
    Module.Finite k Γ(nativePushPullLine (m.ker^n).subschemeι D₀,⊤) := by
  obtain ⟨e⟩ := actual_native_local_marked_fat_line_ground k A m v hv r hm n D₀ hD₀
  let _ : Module.Finite k (A ⧸ (RingHom.ker r.toRingHom)^n) :=
    actual_native_split_marked_power_finite k A r n
  exact Module.Finite.equiv e.symm

theorem actual_native_local_marked_weighted_line_sections_finite
    (k : Type u) [CommRing k] [IsLocalRing k] {Y : Scheme.{u}}
    [Y.Over (Spec (CommRingCat.of k))]
    {ι : Type v} (s : Finset ι) (m : ι → (Spec (CommRingCat.of k) ⟶ Y))
    [∀ i, IsClosedImmersion (m i)]
    (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
    [∀ i, Algebra.FiniteType k (A i)]
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y) [∀ i, IsOpenImmersion (v i)]
    (hv : ∀ i, v i ≫ (Y ↘ Spec (CommRingCat.of k)) =
      Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
    (r : ∀ i, A i →ₐ[k] k)
    (hm : ∀ i, Spec.map (CommRingCat.ofHom (r i).toRingHom) ≫ v i = m i)
    (hd : Pairwise (fun a b => Disjoint (((m a).ker).support : Set ↥Y)
      (((m b).ker).support : Set ↥Y)))
    (n : ι → ℕ) (K : Y.IdealSheafData) (hK : K = ∏ a ∈ s, (m a).ker ^ n a)
    (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀) :
    Module.Finite k Γ(nativePushPullLine K.subschemeι D₀,⊤) := by
  apply actual_native_weighted_tuple_sections_finite k s (fun i => (m i).ker)
    n K hK hd D₀ hD₀
  intro a
  exact actual_native_local_marked_fat_line_finite k (A a.val) (m a.val) (v a.val)
    (hv a.val) (r a.val) (hm a.val) (n a.val) D₀ hD₀

end
end BiranII.NativeLocalMarkedFatLineFinite
