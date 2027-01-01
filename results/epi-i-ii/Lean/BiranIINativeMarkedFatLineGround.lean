import BiranIINativeMarkedFatPointAffineQuotient
import BiranIINativePullbackTrivialOnFrame
import BiranIINativeAffineFrameGround
import BiranIINativeClosedLineDiagramCore

/-! The true thickened original rational mark and actual arbitrary
cofinally framed line have the native ground-linear global section
space of the actual affine marked quotient. No global line triviality,
plane assumption, or surrogate field. Weight zero is included. -/
namespace BiranII.NativeMarkedFatLineGround
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame BiranII.NativeMarkedFatPointAffineQuotient
open BiranII.NativePullbackTrivialOnFrame BiranII.NativeAffineFrameGround
open BiranII.NativeIsoGroundGlobalSections BiranII.NativePushforwardGlobalSectionsCokernel
open BiranII.NativeClosedLineDiagram
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_marked_fat_line_ground
    (k A : Type u) [Field k] [CommRing A] [Algebra k A]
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
  let x : Spec (CommRingCat.of k) := (⊥ : PrimeSpectrum k)
  obtain ⟨U,_hU,hx,⟨e⟩⟩ := hD₀ ⊤ (m x) (TopologicalSpace.Opens.mem_top _)
  have hMark : Set.range m ⊆ Set.range U.ι := by
    rintro _ ⟨y,rfl⟩
    have hy : y = x := Subsingleton.elim _ _
    exact ⟨⟨m y,hy.symm ▸ hx⟩,rfl⟩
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
end
end BiranII.NativeMarkedFatLineGround
