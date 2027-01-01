import EPIActualPolynomialPlaneStructure
import BiranIIOriginalMarkedWeightedJetSectionsFinite

/-! Exact finite fat target on the actual Fin3 polynomial-plane model.
A rational mark is read through one of the three native affine coordinate
charts transported along the specified scheme iso; this is not a generic
smoothness-to-length assertion. Reuse the actual per-mark etale quotient
and literal CRT, without computing any weighted H0 kernel. -/
namespace BiranII.NativeModelPlaneSelectedFatLength
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeProjectiveX0Affine
open BiranII.OriginalLabelledProjectiveSpace
open BiranII.OriginalSurfaceAffineLabel BiranII.NativeClosedLineDiagram
open BiranII.NativeEtaleMarkedQuotientFinite BiranII.NativeMarkedFatLineGround
open BiranII.NativeWeightedTupleSectionsFinite EPIOneMarkedRees
open scoped AlgebraicGeometry BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u v

variable (k : Type u) [Field k]
local notation "G" => (MvPolynomial.homogeneousSubmodule (Fin 3) k)
local notation "P" => (Proj G)
local notation "πP" => (Proj.toSpecCoeff (R := k) G)

/-- The actual ground-preserving affine coordinate chart through the
specified rational mark on the actual plane model. The chart is
obtained from X0 by a verified label permutation, then by the given
model iso, so the mark is never reselected. -/
theorem actual_native_model_plane_mark_affine_coordinate
    {Y : Scheme.{u}} (π : Y ⟶ Spec (CommRingCat.of k)) (e : Y ≅ P)
    (hGround : e.hom ≫ πP = π)
    (m : Spec (CommRingCat.of k) ⟶ Y) :
    ∃ v : Spec (CommRingCat.of (MvPolynomial (Fin 2) k)) ⟶ Y,
      IsOpenImmersion v ∧
      v ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 2) k))) ∧
      Set.range m ⊆ Set.range v := by
  let _ : Subsingleton (Spec (CommRingCat.of k)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum k))
  let x : Spec (CommRingCat.of k) := (⊥ : PrimeSpectrum k)
  let y : P := e.hom (m x)
  let U (i : Fin 3) : (Proj G).Opens := Proj.basicOpen G (MvPolynomial.X i)
  have hcov : (⨆ i, U i) = ⊤ :=
    Proj.iSup_basicOpen_eq_top G MvPolynomial.X (MvPolynomial.irrelevant_eq_span_X (Fin 3) k).le
  have hy : y ∈ (⨆ i, U i) := hcov.symm ▸ Opens.mem_top y
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hy
  let a := labelledProjectiveIso k (Equiv.swap (0 : Fin 3) i)
  let f := xZeroParameterization k ≫ a.hom
  let v := f ≫ e.inv
  let _ : IsOpenImmersion (xZeroParameterization k) := xZeroParameterization_isOpenImmersion k
  let _ : IsOpenImmersion f := by dsimp only [f]; infer_instance
  let _ : IsOpenImmersion v := by dsimp only [v]; infer_instance
  have hpre : a.hom ⁻¹ᵁ U i = U 0 := by
    simpa only [a,U,Equiv.swap_apply_left] using
      labelled_projective_iso_preimage k (Equiv.swap (0 : Fin 3) i) (0 : Fin 3)
  have hzero : (xZeroParameterization k).opensRange = U 0 := by
    apply TopologicalSpace.Opens.ext
    change Set.range (xZeroParameterization k) = (U 0 : Set ↥P)
    rw [← projectiveXZeroAffineIso_hom_over_actual_plane]
    exact congrArg (fun V : (Proj G).Opens => (V : Set ↥P))
      ((Scheme.Hom.opensRange_comp_of_isIso (projectiveXZeroAffineIso k).hom
        (XZeroOpen k).ι).trans (Scheme.Opens.opensRange_ι (XZeroOpen k)))
  have hf : f.opensRange = U i := by
    calc
      _ = a.hom ''ᵁ (xZeroParameterization k).opensRange :=
        Scheme.Hom.opensRange_comp _ _
      _ = a.hom ''ᵁ U 0 := congrArg (a.hom ''ᵁ ·) hzero
      _ = a.hom ''ᵁ (a.hom ⁻¹ᵁ U i) := congrArg (a.hom ''ᵁ ·) hpre.symm
      _ = a.hom.opensRange ⊓ U i := a.hom.image_preimage_eq_opensRange_inf _
      _ = U i := by rw [Scheme.Hom.opensRange_of_isIso,top_inf_eq]
  have hcomp : f ≫ πP =
      Spec.map (CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial (Fin 2) k)) := by
    change (xZeroParameterization k ≫ a.hom) ≫ πP = _
    calc
      _ = xZeroParameterization k ≫ (a.hom ≫ πP) := Category.assoc _ _ _
      _ = xZeroParameterization k ≫ πP :=
        congrArg (xZeroParameterization k ≫ ·)
          (labelled_projective_iso_over_ground k (Equiv.swap (0 : Fin 3) i))
      _ = _ := xZeroParameterization_over_base k
  have hInv : e.inv ≫ π = πP := by
    rw [← hGround,← Category.assoc,e.inv_hom_id,Category.id_comp]
  have hv : v ≫ π =
      Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 2) k))) := by
    calc
      _ = f ≫ (e.inv ≫ π) := Category.assoc _ _ _
      _ = f ≫ πP := congrArg (f ≫ ·) hInv
      _ = _ := by simpa only [MvPolynomial.algebraMap_eq] using hcomp
  have hyf : y ∈ Set.range f := by
    rw [← Scheme.Hom.coe_opensRange f,hf]
    exact hi
  obtain ⟨z,hz⟩ := hyf
  have hMark : Set.range m ⊆ Set.range v := by
    rintro _ ⟨x',rfl⟩
    have hx' : x' = x := Subsingleton.elim _ _
    subst x'
    refine ⟨z,?_⟩
    calc
      v z = e.inv (f z) := rfl
      _ = e.inv y := congrArg (fun w => e.inv w) hz
      _ = m x := by
        change (e.hom ≫ e.inv) (m x) = m x
        exact congrArg (fun f' : Y ⟶ Y => f' (m x)) e.hom_inv_id
  exact ⟨v,inferInstance,hv,hMark⟩

/-- Actual per-mark closed fat target, from the actual chosen affine
coordinate chart and the existing etale marked length theorem. -/
theorem actual_native_model_plane_mark_fat_exact_length
    {Y : Scheme.{u}} (π : Y ⟶ Spec (CommRingCat.of k)) (e : Y ≅ P)
    (hGround : e.hom ≫ πP = π)
    (m : Spec (CommRingCat.of k) ⟶ Y) (hClosed : IsClosedImmersion m)
    (hm : m ≫ π = 𝟙 (Spec (CommRingCat.of k)))
    (w : ℕ) (Q : Y.Modules) (hQ : HasNativeCofinalFrames Q) :
    let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
    Module.Finite k Γ(nativePushPullLine (m.ker ^ w).subschemeι Q,⊤) ∧
      Module.finrank k Γ(nativePushPullLine (m.ker ^ w).subschemeι Q,⊤) = BiranII.tri w := by
  let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
  let _ : IsClosedImmersion m := hClosed
  obtain ⟨v,hOpen,hv,hMark⟩ :=
    actual_native_model_plane_mark_affine_coordinate k π e hGround m
  let _ : IsOpenImmersion v := hOpen
  let A := MvPolynomial (Fin 2) k
  let r : A →ₐ[k] k := originalSurfaceAffinePointCoeff
    (v := v) (p := m) (π := π) (hp := hMark) (hv := hv) (hpk := hm)
  have hr : Spec.map (CommRingCat.ofHom r.toRingHom) ≫ v = m :=
    original_surface_affine_point_reads_label (v := v) (p := m) (π := π)
      (hp := hMark) (hv := hv) (hpk := hm)
  obtain ⟨eFat⟩ := actual_native_marked_fat_line_ground k A m v hv r hr w Q hQ
  let coord : MvPolynomial (Fin 2) k →ₐ[k] A := AlgHom.id k A
  have hEt : coord.toRingHom.Etale :=
    RingHom.Etale.of_bijective (show Function.Bijective (coord.toRingHom) from Function.bijective_id)
  let pt : k × k := (r (coord (MvPolynomial.X 0)),r (coord (MvPolynomial.X 1)))
  have hp : r.toRingHom.comp coord.toRingHom = MvPolynomial.eval (markCoordinate pt) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change r (coord (MvPolynomial.C c)) = MvPolynomial.eval (markCoordinate pt) (MvPolynomial.C c)
      rw [MvPolynomial.algHom_C,r.commutes,Algebra.algebraMap_self_apply,MvPolynomial.eval_C]
    · intro b
      change r (coord (MvPolynomial.X b)) = MvPolynomial.eval (markCoordinate pt) (MvPolynomial.X b)
      rw [MvPolynomial.eval_X]
      fin_cases b <;> rfl
  obtain ⟨hF,hLen⟩ := actual_native_etale_marked_quotient_exact_length k A coord hEt r pt hp w
  let _ : Module.Finite k (A ⧸ (RingHom.ker r.toRingHom)^w) := hF
  exact ⟨Module.Finite.equiv eFat.symm,eFat.finrank_eq.trans hLen⟩

/-- Exact selected physical fat target length on this actual plane
model. All original labels and weights are kept; use the already
verified actual CRT for the pairwise disjoint marked support. -/
theorem actual_native_model_plane_selected_fat_length
    {Y : Scheme.{u}} (π : Y ⟶ Spec (CommRingCat.of k)) (e : Y ≅ P)
    (hGround : e.hom ≫ πP = π)
    {ι : Type v} (s : Finset ι)
    (m : ι → (Spec (CommRingCat.of k) ⟶ Y))
    (hClosed : ∀ a, IsClosedImmersion (m a))
    (hm : ∀ a, m a ≫ π = 𝟙 (Spec (CommRingCat.of k)))
    (hd : Pairwise (fun a b => Disjoint (((m a).ker).support : Set ↥Y)
      (((m b).ker).support : Set ↥Y)))
    (w : ι → ℕ) (K : Y.IdealSheafData) (hK : K = ∏ a ∈ s, (m a).ker ^ w a)
    (Q : Y.Modules) (hQ : HasNativeCofinalFrames Q) :
    let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
    Module.Finite k Γ(nativePushPullLine K.subschemeι Q,⊤) ∧
      Module.finrank k Γ(nativePushPullLine K.subschemeι Q,⊤) =
        ∑ a ∈ s, BiranII.tri (w a) := by
  let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
  have hLen (a : s) :
      Module.Finite k Γ(nativePushPullLine ((m a.val).ker ^ w a.val).subschemeι Q,⊤) ∧
      Module.finrank k Γ(nativePushPullLine ((m a.val).ker ^ w a.val).subschemeι Q,⊤) =
        BiranII.tri (w a.val) :=
    actual_native_model_plane_mark_fat_exact_length k π e hGround (m a.val)
      (hClosed a.val) (hm a.val) (w a.val) Q hQ
  obtain ⟨hF,hL⟩ := actual_native_weighted_tuple_sections_exact_length k s
    (fun a => (m a).ker) w K hK hd Q hQ (fun a => (hLen a).1)
  refine ⟨hF,hL.trans ?_⟩
  calc
    _ = ∑ a : s, BiranII.tri (w a.val) :=
      Finset.sum_congr rfl (fun a _ => (hLen a).2)
    _ = ∑ a ∈ s, BiranII.tri (w a) :=
      Finset.sum_attach s (fun a => BiranII.tri (w a))

end
end BiranII.NativeModelPlaneSelectedFatLength
