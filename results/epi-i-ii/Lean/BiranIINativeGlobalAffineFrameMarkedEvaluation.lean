import BiranIINativeMarkedFatLineGround
import BiranIIActualFramedSectionPullbackCoefficient
import BiranIINativePullbackTopUnitNaturality

/-! Actual global sections of an arbitrary module with a chosen
frame on a genuine affine chart. The same ground-linear coefficient
map, independent of the mark and its order, evaluates in the literal
native fat quotient of any closed rational mark factoring through
that chart. No dimension or maximal-rank premise. -/
namespace BiranII.NativeGlobalAffineFrameMarkedEvaluation
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open BiranII.NativeMarkedFatPointAffineQuotient
open BiranII.NativeAffineFrameGround BiranII.NativePushforwardGlobalSectionsCokernel
open BiranII.NativeIsoGroundGlobalSections BiranII.NativePullbackTopUnitNaturality
open BiranII.NativeClosedLineDiagram BiranII.ActualFramedSectionPullbackCoefficient
open EPIPaperI.CriticalNativeUnitPullbackStructural
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

private def affineUnitGroundEquiv
    (k A : Type u) [CommRing k] [CommRing A] [Algebra k A] :
    let X := Spec (CommRingCat.of A)
    let _ : X.Over (Spec (CommRingCat.of k)) :=
      ⟨Spec.map (CommRingCat.ofHom (algebraMap k A))⟩
    Γ(nativeUnit X,⊤) ≃ₗ[k] A := by
  intro X hX
  let _ : X.Over (Spec (CommRingCat.of k)) := hX
  let O := nativeUnit X
  let _ : Module Γ(X,⊤) Γ(O,⊤) := (O.val.obj (op (⊤ : X.Opens))).isModule
  let eTop : Γ(O,⊤) ≃ₗ[Γ(X,⊤)] Γ(X,⊤) := {
    toFun := fun z => z
    invFun := fun z => z
    left_inv _ := rfl
    right_inv _ := rfl
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  exact nativeActualAffineFrameGroundEquiv k A O eTop

/-- Coefficient of the literal pullback of the original global section
in the fixed affine chart frame, using the actual ΓSpecIso. -/
def nativeActualGlobalAffineFrameCoefficientMap
    (k A : Type u) [Field k] [CommRing A] [Algebra k A]
    {Y : Scheme.{u}} [Y.Over (Spec (CommRingCat.of k))]
    (v : Spec (CommRingCat.of A) ⟶ Y)
    (hv : v ≫ (Y ↘ Spec (CommRingCat.of k)) =
      Spec.map (CommRingCat.ofHom (algebraMap k A)))
    (M : Y.Modules) (e : (pullback v).obj M ≅ nativeUnit (Spec (CommRingCat.of A))) :
    Γ(M,⊤) →ₗ[k] A := by
  let X := Spec (CommRingCat.of A)
  let _ : X.Over (Spec (CommRingCat.of k)) :=
    ⟨Spec.map (CommRingCat.ofHom (algebraMap k A))⟩
  let _ : v.IsOver (Spec (CommRingCat.of k)) := ⟨hv⟩
  let P := (pullback v).obj M
  let E := (nativeActualPushforwardGlobalSectionsEquiv k v P).trans
    ((nativeActualModuleIsoGroundSections k e).trans (affineUnitGroundEquiv k A))
  exact E.toLinearMap.comp (nativeActualGroundSectionsMap k (nativePushPullLineUnit v M))

theorem actual_native_global_affine_frame_coefficient_apply
    (k A : Type u) [Field k] [CommRing A] [Algebra k A]
    {Y : Scheme.{u}} [Y.Over (Spec (CommRingCat.of k))]
    (v : Spec (CommRingCat.of A) ⟶ Y)
    (hv : v ≫ (Y ↘ Spec (CommRingCat.of k)) =
      Spec.map (CommRingCat.ofHom (algebraMap k A)))
    (M : Y.Modules) (e : (pullback v).obj M ≅ nativeUnit (Spec (CommRingCat.of A)))
    (s : Γ(M,⊤)) :
    nativeActualGlobalAffineFrameCoefficientMap k A v hv M e s =
      (Scheme.ΓSpecIso (CommRingCat.of A)).hom
        (e.hom.app ⊤ ((nativePushPullLineUnit v M).app ⊤ s)) :=
  rfl

theorem actual_native_global_affine_frame_marked_evaluation
    (k A : Type u) [Field k] [CommRing A] [Algebra k A]
    {Y : Scheme.{u}} [Y.Over (Spec (CommRingCat.of k))]
    (v : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion v]
    (hv : v ≫ (Y ↘ Spec (CommRingCat.of k)) =
      Spec.map (CommRingCat.ofHom (algebraMap k A)))
    (M : Y.Modules) (e : (pullback v).obj M ≅ nativeUnit (Spec (CommRingCat.of A)))
    (m : Spec (CommRingCat.of k) ⟶ Y) [IsClosedImmersion m]
    (r : A →ₐ[k] k) (hm : Spec.map (CommRingCat.ofHom r.toRingHom) ≫ v = m)
    (n : ℕ) :
    ∃ E : Γ(nativePushPullLine (m.ker^n).subschemeι M,⊤) ≃ₗ[k]
      (A ⧸ (RingHom.ker r.toRingHom)^n),
      ∀ s : Γ(M,⊤),
        E ((nativePushPullLineUnit (m.ker^n).subschemeι M).app ⊤ s) =
          Ideal.Quotient.mk ((RingHom.ker r.toRingHom)^n)
            (nativeActualGlobalAffineFrameCoefficientMap k A v hv M e s) := by
  let J := m.ker^n
  let I := (RingHom.ker r.toRingHom)^n
  let C := A ⧸ I
  let X := Spec (CommRingCat.of A)
  let W := Spec (CommRingCat.of C)
  let Z := J.subscheme
  let i : Z ⟶ Y := J.subschemeι
  let q : W ⟶ X := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  obtain ⟨b,hb⟩ := actual_native_marked_fat_point_affine_quotient
    (CommRingCat.ofHom r.toRingHom) m v hm n
  have hb' : b.hom ≫ i = q ≫ v := hb
  let _ : Z.Over (Spec (CommRingCat.of k)) := ⟨i ≫ (Y ↘ Spec (CommRingCat.of k))⟩
  let _ : W.Over (Spec (CommRingCat.of k)) :=
    ⟨Spec.map (CommRingCat.ofHom (algebraMap k C))⟩
  let _ : i.IsOver (Spec (CommRingCat.of k)) := ⟨rfl⟩
  have hGround : b.hom ≫ (i ≫ (Y ↘ Spec (CommRingCat.of k))) =
      Spec.map (CommRingCat.ofHom (algebraMap k C)) := by
    rw [← Category.assoc,hb',Category.assoc,hv,← Spec.map_comp,← CommRingCat.ofHom_comp]
  let _ : b.hom.IsOver (Spec (CommRingCat.of k)) := ⟨hGround⟩
  let P := (pullback v).obj M
  let T := (pullback i).obj M
  let Q := (pullback b.hom).obj T
  let D : Q ≅ (pullback q).obj P :=
    (pullbackComp b.hom i).app M ≪≫ (pullbackCongr hb').app M ≪≫
      ((pullbackComp q v).app M).symm
  let G : (pullback q).obj P ≅ nativeUnit W :=
    (pullback q).mapIso e ≪≫ nativePullbackUnitIso q
  let c : Q ≅ nativeUnit W := D ≪≫ G
  let e₁ := nativeActualPushforwardGlobalSectionsEquiv k i T
  let e₂ := nativeActualIsoPullbackGroundSections k b T
  let e₃ := nativeActualModuleIsoGroundSections k c
  let e₄ := affineUnitGroundEquiv k C
  refine ⟨e₁.trans (e₂.trans (e₃.trans e₄)),fun s => ?_⟩
  let z : Γ(P,⊤) := (nativePushPullLineUnit v M).app ⊤ s
  let z₁ : Γ(T,⊤) := (nativePushPullLineUnit i M).app ⊤ s
  let z₂ : Γ(Q,⊤) := (nativePushPullLineUnit b.hom T).app ⊤ z₁
  let z₃ : Γ((pullback q).obj P,⊤) := (nativePushPullLineUnit q P).app ⊤ z
  let d₁ := (pullbackComp b.hom i).app M
  let d₂ := (pullbackCongr hb').app M
  let d₃ := ((pullbackComp q v).app M).symm
  let y₁ : Γ((pullback (b.hom ≫ i)).obj M,⊤) :=
    ((pullbackPushforwardAdjunction (b.hom ≫ i)).unit.app M).app ⊤ s
  let y₂ : Γ((pullback (q ≫ v)).obj M,⊤) :=
    ((pullbackPushforwardAdjunction (q ≫ v)).unit.app M).app ⊤ s
  have h₁ : d₁.hom.app ⊤ z₂ = y₁ :=
    actual_native_pullback_top_unit_comp i b.hom M s
  have h₂ : d₂.hom.app ⊤ y₁ = y₂ :=
    actual_native_pullback_top_unit_congr hb' M s
  have h₃ : d₃.hom.app ⊤ y₂ = z₃ :=
    EPI.ActualNativePullbackSections.actualNativePullSection_comp v q M ⊤ s
  have hD : D.hom.app ⊤ z₂ = z₃ := by
    change d₃.hom.app ⊤ (d₂.hom.app ⊤ (d₁.hom.app ⊤ z₂)) = z₃
    exact (congrArg (fun y : Γ((pullback (b.hom ≫ i)).obj M,⊤) =>
      d₃.hom.app ⊤ (d₂.hom.app ⊤ y)) h₁).trans
      ((congrArg (fun y : Γ((pullback (q ≫ v)).obj M,⊤) =>
        d₃.hom.app ⊤ y) h₂).trans h₃)
  have hG : G.hom.app ⊤ z₃ = (q.app (⊤ : X.Opens)).hom (e.hom.app ⊤ z) :=
    actual_framed_section_pullback_reads_native_app q P e ⊤ z
  have hNat := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (Ideal.Quotient.mk I))
  have hRead : (Scheme.ΓSpecIso (CommRingCat.of C)).hom
        ((q.app (⊤ : X.Opens)).hom (e.hom.app ⊤ z)) =
      Ideal.Quotient.mk I ((Scheme.ΓSpecIso (CommRingCat.of A)).hom (e.hom.app ⊤ z)) := by
    exact congrArg (fun a : Γ(X,⊤) ⟶ CommRingCat.of C => a (e.hom.app ⊤ z)) hNat
  change (Scheme.ΓSpecIso (CommRingCat.of C)).hom (G.hom.app ⊤ (D.hom.app ⊤ z₂)) = _
  calc
    _ = (Scheme.ΓSpecIso (CommRingCat.of C)).hom (G.hom.app ⊤ z₃) :=
      congrArg (fun w : Γ((pullback q).obj P,⊤) =>
        (Scheme.ΓSpecIso (CommRingCat.of C)).hom (G.hom.app ⊤ w)) hD
    _ = (Scheme.ΓSpecIso (CommRingCat.of C)).hom
      ((q.app (⊤ : X.Opens)).hom (e.hom.app ⊤ z)) :=
      congrArg (Scheme.ΓSpecIso (CommRingCat.of C)).hom hG
    _ = Ideal.Quotient.mk I ((Scheme.ΓSpecIso (CommRingCat.of A)).hom (e.hom.app ⊤ z)) := hRead
    _ = _ := congrArg (Ideal.Quotient.mk I)
      (actual_native_global_affine_frame_coefficient_apply k A v hv M e s).symm

end
end BiranII.NativeGlobalAffineFrameMarkedEvaluation
