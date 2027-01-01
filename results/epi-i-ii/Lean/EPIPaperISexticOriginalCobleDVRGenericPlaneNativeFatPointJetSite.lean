import EPIPaperISexticOriginalCobleDVRGenericPlaneNativeReadback
import EPIPaperISexticOriginalCobleDVRGenericProjectiveMarkedProduct
import BiranIISelectedOriginalPlaneJetSite

/-! The actual Coble generic projective plane is already the literal
Fin3 plane over Frac K[[τ]]. On each of its ten actual original
marked sections, the native weighted closed summand has the true
polynomial fat-point quotient and literal homogeneous dehomogenization.
The homogeneous source is one fixed native map, independent of i. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Scheme.Modules
open BiranII.NativeActualClosedJetEvaluation BiranII.NativeActualPlaneHomogeneousSource
open BiranII.NativeMarkedFatPointAffineQuotient BiranII.NativeClosedLineDiagram
open BiranII.SelectedOriginalPlaneJetSite EPIOneMarkedRees
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIPaperI.CriticalProperRelativeProjectiveX0Affine
open EPIPaperI.CriticalProjectiveFormsFatPointJets
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev L := FractionRing (PowerSeries K)
private abbrev P := OriginalCobleDVRGenericPlane K
private abbrev G := planeGrading (L K)
private abbrev T (d : ℕ) := Proj.twistingSheaf (G K) (d : ℤ)
private abbrev a := 𝟙 (P K)
private abbrev cη := Proj.toSpecCoeff (R := L K) (G K)
private abbrev m (i : Fin 10) := originalCobleDVRGenericProjectiveMark K v i
private abbrev p (i : Fin 10) := originalCobleDVRGenericMarks K v i
private abbrev J (i : Fin 10) (n : ℕ) := (m K v i).ker^n

local instance actual_generic_plane_ground : (P K).Over (Spec (CommRingCat.of (L K))) := ⟨cη K⟩
omit [CharZero K] [IsAlgClosed K] in
private theorem ha : a K ≫ cη K = CategoryTheory.over (P K) (Spec (CommRingCat.of (L K))) :=
  Category.id_comp _
private abbrev eQ (d : ℕ) : (pullback (a K)).obj (T K d) ≅ T K d := (pullbackId (P K)).app (T K d)

def originalCobleDVRGenericPlaneNativeHomogeneousSource (d : ℕ) :
    G K d ≃ₗ[L K] Γ(T K d,⊤) :=
  nativeActualPlaneHomogeneousSource (L K) d (a K) (ha K) (T K d) (eQ K d)

theorem original_Coble_actual_generic_plane_native_fat_point_jet_site
    (i : Fin 10) (n d : ℕ) :
    ∃ e : Γ(nativePushPullLine (J K v i n).subschemeι (T K d),⊤) ≃ₗ[L K]
        (MvPolynomial (Fin 2) (L K) ⧸ markedIdeal (p K v i)^n),
      ∀ F : G K d,
        e ((nativePushPullLineUnit (J K v i n).subschemeι (T K d)).app ⊤
          (originalCobleDVRGenericPlaneNativeHomogeneousSource K d F)) =
        Ideal.Quotient.mk (markedIdeal (p K v i)^n)
          (TauCeti.dehomogenize (R := L K) (0 : Fin 3) F.val) := by
  let k := L K
  let z := p K v i
  let C := MvPolynomial (Fin 2) k ⧸ markedIdeal z^n
  let q := Ideal.Quotient.mkₐ k (markedIdeal z^n)
  let J₀ := J K v i n
  let j := xZeroParameterization k
  let _ : IsOpenImmersion j := xZeroParameterization_isOpenImmersion k
  let _ : IsClosedImmersion (m K v i) := originalCobleDVRGenericProjectiveMark_isClosedImmersion K v i
  let ev := MvPolynomial.eval (markCoordinate z)
  have hm : Spec.map (CommRingCat.ofHom ev) ≫ j = m K v i :=
    (originalCobleDVRGenericProjectiveMark_native_eval K v i).symm
  have hFat : ∃ b : Spec (CommRingCat.of C) ≅ J₀.subscheme,
      b.hom ≫ J₀.subschemeι = Spec.map (CommRingCat.ofHom q.toRingHom) ≫ j := by
    let L₀ := RingHom.ker ev
    let P₀ (I : Ideal (MvPolynomial (Fin 2) k)) : Prop :=
      ∃ b : Spec (CommRingCat.of (MvPolynomial (Fin 2) k ⧸ I^n)) ≅ J₀.subscheme,
        b.hom ≫ J₀.subschemeι = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I^n))) ≫ j
    have hL : L₀ = markedIdeal z := actual_original_mark_eval_kernel k z
    have h₀ : P₀ L₀ := actual_native_marked_fat_point_affine_quotient (CommRingCat.ofHom ev) (m K v i) j hm n
    exact (congrArg P₀ hL).mp h₀
  obtain ⟨b,hb⟩ := hFat
  have hComp : b.hom ≫ (J₀.subschemeι ≫ a K) =
      Spec.map (CommRingCat.ofHom q.toRingHom) ≫ j :=
    (congrArg (b.hom ≫ ·) (Category.comp_id J₀.subschemeι)).trans hb
  exact actual_native_closed_jet_evaluation_ground k C d (a K) (ha K) (T K d)
    (eQ K d) J₀.subschemeι b q hComp

end EPIPaperISexticProj.E0AlgebraicSpecialization
