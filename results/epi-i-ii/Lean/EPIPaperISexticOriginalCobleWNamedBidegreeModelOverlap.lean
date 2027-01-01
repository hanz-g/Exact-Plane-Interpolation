import EPIPaperISexticOriginalCobleWNamedBidegreeCellPureValue
import EPIActualNativeSignedModelFactorOverlap
import EPIActualSiteTensorPureFrameTransition

/-! Read the canonical named O_W(h,q) model on the actual original
projected Euler rectangle. The two edge scalars here are computed
from the literal ordered ratios under p_y and p_z. The existence of
the geometric Euler p_z or its coincidence with physical Rees ratios
is not asserted. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualNativeLaurentChartReadback EPI.ActualSignedProjPulledFrames
open EPI.ActualSiteTensorSection
open scoped AlgebraicGeometry
set_option autoImplicit false

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K v
private abbrev YMap := originalCobleDVRSecondWToBinaryGamma K v
variable (p_z : W K v ⟶ Proj (grade K))
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
private abbrev C (i j : Fin 2) := originalCobleDVRSecondWActualEulerCell K v p_z i j
private abbrev Xo (i : Fin 2) := Proj.basicOpen (grade K) (MvPolynomial.X i)
private abbrev hf (i : Fin 2) := originalCobleDVRSecondWBinaryLiteralDegreeOne K i
private abbrev A (h : ℤ) := (pullback (YMap K v)).obj (Proj.twistingSheaf (grade K) h)
private abbrev B (q : ℕ) := (pullback p_z).obj (Proj.twistingSheaf (grade K) (q : ℤ))
private abbrev D (h : ℤ) (q : ℕ) := originalCobleWNamedBidegreeLine K v p_z h q
private abbrev E (h : ℤ) (q : ℕ) (i j : Fin 2) := originalCobleWNamedBidegreeCellFrame K v p_z h q i j
private abbrev HY (i k j : Fin 2) := C K v p_z i j ⊓ C K v p_z k j
private abbrev HZ (i j l : Fin 2) := C K v p_z i j ⊓ C K v p_z i l

private theorem yMember (i j : Fin 2) : C K v p_z i j ≤ (YMap K v) ⁻¹ᵁ Xo K i := inf_le_left
private theorem zMember (i j : Fin 2) : C K v p_z i j ≤ p_z ⁻¹ᵁ Xo K j := inf_le_right
private theorem yMeet (i k j : Fin 2) : HY K v p_z i k j ≤ (YMap K v) ⁻¹ᵁ (Xo K i ⊓ Xo K k) := by
  rw [Scheme.Hom.preimage_inf]
  exact le_inf (inf_le_left.trans (yMember K v p_z i j)) (inf_le_right.trans (yMember K v p_z k j))
private theorem zMeet (i j l : Fin 2) : HZ K v p_z i j l ≤ p_z ⁻¹ᵁ (Xo K j ⊓ Xo K l) := by
  rw [Scheme.Hom.preimage_inf]
  exact le_inf (inf_le_left.trans (zMember K v p_z i j)) (inf_le_right.trans (zMember K v p_z i l))

private abbrev yAmbient (i k j : Fin 2) :=
  nativeProjectedSignedRatioUnit (grade K) (YMap K v) (hf K i) (hf K k)
    (Xo K i ⊓ Xo K k) inf_le_left inf_le_right (HY K v p_z i k j) (yMeet K v p_z i k j)
private abbrev zAmbient (i j l : Fin 2) :=
  nativeProjectedSignedRatioUnit (grade K) p_z (hf K j) (hf K l)
    (Xo K j ⊓ Xo K l) inf_le_left inf_le_right (HZ K v p_z i j l) (zMeet K v p_z i j l)

/-- The literal p_y ratio on the native top ring of the actual horizontal edge. -/
def originalCobleWNamedBidegreeModelHorizontalUnit (i k j : Fin 2) :
    (Γ((HY K v p_z i k j).toScheme,⊤))ˣ :=
  Units.map (HY K v p_z i k j).topIso.inv.hom.toMonoidHom (yAmbient K v p_z i k j)

/-- The literal p_z ratio on the native top ring of the actual vertical edge. -/
def originalCobleWNamedBidegreeModelVerticalUnit (i j l : Fin 2) :
    (Γ((HZ K v p_z i j l).toScheme,⊤))ˣ :=
  Units.map (HZ K v p_z i j l).topIso.inv.hom.toMonoidHom (zAmbient K v p_z i j l)

private abbrev ys (h : ℤ) (i j : Fin 2) :=
  ambientCompatibleFrameSection (A K v h) (C K v p_z i j)
    (originalCobleWNamedBidegreeCellBaseFrame K v p_z h i j)
private abbrev zs (q : ℕ) (i j : Fin 2) :=
  ambientCompatibleFrameSection (B K v p_z q) (C K v p_z i j)
    (originalCobleWNamedBidegreeCellFibreFrame K v p_z q i j)

private theorem original_model_edge_from_factor_values (h : ℤ) (q : ℕ)
    (i j k l : Fin 2) (T : (W K v).Opens) (t₀ : T ≤ C K v p_z i j) (t₁ : T ≤ C K v p_z k l)
    (a b : Γ(W K v,T))
    (ha : (A K v h).presheaf.map (homOfLE t₁).op (ys K v p_z h k l) =
      a • (A K v h).presheaf.map (homOfLE t₀).op (ys K v p_z h i j))
    (hb : (B K v p_z q).presheaf.map (homOfLE t₁).op (zs K v p_z q k l) =
      b • (B K v p_z q).presheaf.map (homOfLE t₀).op (zs K v p_z q i j)) :
    (nativeDirectSubopenFrame t₁ (D K v p_z h q) (E K v p_z h q k l)).hom =
      (O T.toScheme).globalSectionsSmul (T.topIso.inv (a*b)) ≫
        (nativeDirectSubopenFrame t₀ (D K v p_z h q) (E K v p_z h q i j)).hom :=
  actual_native_tensor_frame_transition_of_pure_factor_values (A K v h) (B K v p_z q)
    t₀ t₁ (E K v p_z h q i j) (E K v p_z h q k l)
    (ys K v p_z h i j) (ys K v p_z h k l) (zs K v p_z q i j) (zs K v p_z q k l)
    (original_Coble_W_named_bidegree_cell_frame_is_pure K v p_z h q i j)
    (original_Coble_W_named_bidegree_cell_frame_is_pure K v p_z h q k l)
    a b ha hb

set_option maxRecDepth 1600 in
theorem original_Coble_W_named_model_horizontal_edge (h : ℤ) (q : ℕ) (i k j : Fin 2) :
    let T := HY K v p_z i k j
    (nativeDirectSubopenFrame (show T ≤ C K v p_z k j from inf_le_right)
      (D K v p_z h q) (E K v p_z h q k j)).hom =
      (O T.toScheme).globalSectionsSmul
        (↑(originalCobleWNamedBidegreeModelHorizontalUnit K v p_z i k j ^ h) : Γ(T.toScheme,⊤)) ≫
          (nativeDirectSubopenFrame (show T ≤ C K v p_z i j from inf_le_left)
            (D K v p_z h q) (E K v p_z h q i j)).hom := by
  let T := HY K v p_z i k j
  let t₀ : T ≤ C K v p_z i j := inf_le_left
  let t₁ : T ≤ C K v p_z k j := inf_le_right
  let r := yAmbient K v p_z i k j
  let a : Γ(W K v,T) := ↑(r^h)
  have hy := actual_native_signed_model_factor_overlap (grade K) (YMap K v) h
    (hf K i) (hf K k) (C K v p_z i j) (C K v p_z k j)
    (yMember K v p_z i j) (yMember K v p_z k j) (Xo K i ⊓ Xo K k)
    inf_le_left inf_le_right T t₀ t₁ (yMeet K v p_z i k j)
  have hz := actual_native_signed_model_factor_same_axis (grade K) p_z (q : ℤ)
    (hf K j) (C K v p_z i j) (C K v p_z k j)
    (zMember K v p_z i j) (zMember K v p_z k j) T t₀ t₁
  have hz' : (B K v p_z q).presheaf.map (homOfLE t₁).op (zs K v p_z q k j) =
      (1 : Γ(W K v,T)) • (B K v p_z q).presheaf.map (homOfLE t₀).op (zs K v p_z q i j) :=
    hz.trans (one_smul _ _).symm
  have hs : T.topIso.inv (a*1) =
      (↑(originalCobleWNamedBidegreeModelHorizontalUnit K v p_z i k j ^ h) : Γ(T.toScheme,⊤)) := by
    rw [mul_one]
    exact congrArg (fun u : (Γ(T.toScheme,⊤))ˣ => (↑u : Γ(T.toScheme,⊤)))
      (map_zpow (Units.map T.topIso.inv.hom.toMonoidHom) r h)
  exact (original_model_edge_from_factor_values K v p_z h q i j k j T t₀ t₁ a 1 hy hz').trans
    (congrArg (fun b : Γ(T.toScheme,⊤) => (O T.toScheme).globalSectionsSmul b ≫
      (nativeDirectSubopenFrame t₀ (D K v p_z h q) (E K v p_z h q i j)).hom) hs)

set_option maxRecDepth 1600 in
theorem original_Coble_W_named_model_vertical_edge (h : ℤ) (q : ℕ) (i j l : Fin 2) :
    let T := HZ K v p_z i j l
    (nativeDirectSubopenFrame (show T ≤ C K v p_z i l from inf_le_right)
      (D K v p_z h q) (E K v p_z h q i l)).hom =
      (O T.toScheme).globalSectionsSmul
        (↑(originalCobleWNamedBidegreeModelVerticalUnit K v p_z i j l ^ q) : Γ(T.toScheme,⊤)) ≫
          (nativeDirectSubopenFrame (show T ≤ C K v p_z i j from inf_le_left)
            (D K v p_z h q) (E K v p_z h q i j)).hom := by
  let T := HZ K v p_z i j l
  let t₀ : T ≤ C K v p_z i j := inf_le_left
  let t₁ : T ≤ C K v p_z i l := inf_le_right
  let r := zAmbient K v p_z i j l
  let b : Γ(W K v,T) := ↑(r^q)
  have hy := actual_native_signed_model_factor_same_axis (grade K) (YMap K v) h
    (hf K i) (C K v p_z i j) (C K v p_z i l)
    (yMember K v p_z i j) (yMember K v p_z i l) T t₀ t₁
  have hy' : (A K v h).presheaf.map (homOfLE t₁).op (ys K v p_z h i l) =
      (1 : Γ(W K v,T)) • (A K v h).presheaf.map (homOfLE t₀).op (ys K v p_z h i j) :=
    hy.trans (one_smul _ _).symm
  have hz := actual_native_signed_model_factor_overlap (grade K) p_z (q : ℤ)
    (hf K j) (hf K l) (C K v p_z i j) (C K v p_z i l)
    (zMember K v p_z i j) (zMember K v p_z i l) (Xo K j ⊓ Xo K l)
    inf_le_left inf_le_right T t₀ t₁ (zMeet K v p_z i j l)
  rw [zpow_natCast] at hz
  have hs : T.topIso.inv (1*b) =
      (↑(originalCobleWNamedBidegreeModelVerticalUnit K v p_z i j l ^ q) : Γ(T.toScheme,⊤)) := by
    rw [one_mul]
    exact congrArg (fun u : (Γ(T.toScheme,⊤))ˣ => (↑u : Γ(T.toScheme,⊤)))
      (map_pow (Units.map T.topIso.inv.hom.toMonoidHom) r q)
  exact (original_model_edge_from_factor_values K v p_z h q i j i l T t₀ t₁ 1 b hy' hz).trans
    (congrArg (fun a : Γ(T.toScheme,⊤) => (O T.toScheme).globalSectionsSmul a ≫
      (nativeDirectSubopenFrame t₀ (D K v p_z h q) (E K v p_z h q i j)).hom) hs)

end EPIPaperISexticProj.E0AlgebraicSpecialization
