import EPIPaperIOriginalBinaryQuadraticEulerLocalUnits
import BiranIINativeBasisShortExact
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-! Paper I, Lemma 2.4. The native Euler row for every base-point-free pair of literal quadratic
forms on the actual binary Proj. The first map is (-Q₁,Q₀), the second (Q₀,Q₁). On the actual
nonvanishing-open basis either Q₀ or Q₁ is invertible in both needed twist shifts, and the
cofinal native short-exact criterion applies. -/
noncomputable section
namespace EPIPaperI.OriginalBinaryQuadraticEulerSequence
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules HomogeneousLocalization TopologicalSpace
open EPI.ProjSignedHomogeneousShift EPI.ProjHomogeneousSectionFrame
open EPI.ProjNegativeHomogeneousMultiplication
open EPIPaperI.OriginalBinaryQuadraticEulerLocalUnits
open BiranII.NativeBasisShortExact
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

private theorem sectionwise_euler_exact
    {X : Scheme.{u}} {A B C : X.Modules}
    (a b : A ⟶ B) (c d : B ⟶ C) (hcomm : a ≫ d = b ≫ c) (U : X.Opens)
    (hUnit : (Function.Bijective (a.app U) ∧ Function.Bijective (c.app U)) ∨
      (Function.Bijective (b.app U) ∧ Function.Bijective (d.app U))) :
    Function.Injective ((biprod.lift (-b) a).app U) ∧
    Function.Exact ((biprod.lift (-b) a).app U) ((biprod.desc c d).app U) ∧
    Function.Surjective ((biprod.desc c d).app U) := by
  let f : A ⟶ B ⊞ B := biprod.lift (-b) a
  let g : B ⊞ B ⟶ C := biprod.desc c d
  let i₀ : B ⟶ B ⊞ B := biprod.inl
  let i₁ : B ⟶ B ⊞ B := biprod.inr
  let p₀ : B ⊞ B ⟶ B := biprod.fst
  let p₁ : B ⊞ B ⟶ B := biprod.snd
  have hdecomp (s : Γ(B ⊞ B,U)) :
      i₀.app U (p₀.app U s) + i₁.app U (p₁.app U s) = s := by
    have H : p₀ ≫ i₀ + p₁ ≫ i₁ = 𝟙 (B ⊞ B) := biprod.total
    have h := congrArg (fun k : (B ⊞ B) ⟶ (B ⊞ B) => k.app U s) H
    simpa only [Hom.add_app,Hom.comp_app,Hom.id_app,AddCommGrpCat.hom_add_apply,
      ConcreteCategory.comp_apply,ConcreteCategory.id_apply] using h
  have hpair (s t : Γ(B ⊞ B,U))
      (h₀ : p₀.app U s = p₀.app U t) (h₁ : p₁.app U s = p₁.app U t) : s = t :=
    (hdecomp s).symm.trans
      ((congrArg₂ (· + ·) (congrArg (fun z : Γ(B,U) => i₀.app U z) h₀)
        (congrArg (fun z : Γ(B,U) => i₁.app U z) h₁)).trans (hdecomp t))
  have hleft (s : Γ(A,U)) : p₀.app U (f.app U s) = -(b.app U s) := by
    have h := congrArg (fun k : A ⟶ B => k.app U s) (biprod.lift_fst (-b) a)
    change p₀.app U (f.app U s) = -(b.app U s) at h
    exact h
  have hright (s : Γ(A,U)) : p₁.app U (f.app U s) = a.app U s :=
    congrArg (fun k : A ⟶ B => k.app U s) (biprod.lift_snd (-b) a)
  have hqinl (z : Γ(B,U)) : g.app U (i₀.app U z) = c.app U z :=
    congrArg (fun k : B ⟶ C => k.app U z) (biprod.inl_desc c d)
  have hqinr (z : Γ(B,U)) : g.app U (i₁.app U z) = d.app U z :=
    congrArg (fun k : B ⟶ C => k.app U z) (biprod.inr_desc c d)
  have hdesc (z : Γ(B ⊞ B,U)) :
      g.app U z = c.app U (p₀.app U z) + d.app U (p₁.app U z) := by
    calc
      _ = g.app U (i₀.app U (p₀.app U z) + i₁.app U (p₁.app U z)) :=
        congrArg (g.app U).hom (hdecomp z).symm
      _ = _ := (map_add (g.app U).hom _ _).trans
        (congrArg₂ (· + ·) (hqinl _) (hqinr _))
  have hcommv (s : Γ(A,U)) : d.app U (a.app U s) = c.app U (b.app U s) :=
    congrArg (fun k : A ⟶ C => k.app U s) hcomm
  have hkill (s : Γ(A,U)) : g.app U (f.app U s) = 0 := by
    calc
      _ = c.app U (-(b.app U s)) + d.app U (a.app U s) := by
        rw [hdesc,hleft,hright]
      _ = -(c.app U (b.app U s)) + c.app U (b.app U s) :=
        congrArg₂ (· + ·) (map_neg (c.app U).hom _) (hcommv s)
      _ = 0 := neg_add_cancel _
  change Function.Injective (f.app U) ∧ Function.Exact (f.app U) (g.app U) ∧
    Function.Surjective (g.app U)
  rcases hUnit with ⟨ha,hc⟩ | ⟨hb,hd⟩
  · refine ⟨?_,?_,?_⟩
    · intro s t h
      apply ha.injective
      exact (hright s).symm.trans
        ((congrArg (fun z : Γ(B ⊞ B,U) => p₁.app U z) h).trans (hright t))
    · intro z
      constructor
      · intro hz
        obtain ⟨s,hs⟩ := ha.surjective (p₁.app U z)
        have hsum := (hdesc z).symm.trans hz
        rw [← hs,hcommv s] at hsum
        have h₀ : p₀.app U z = -(b.app U s) :=
          hc.injective ((eq_neg_of_add_eq_zero_left hsum).trans
            (map_neg (c.app U).hom _).symm)
        exact ⟨s,hpair _ _ ((hleft s).trans h₀.symm) ((hright s).trans hs)⟩
      · rintro ⟨s,rfl⟩
        exact hkill s
    · intro z
      obtain ⟨w,hw⟩ := hc.surjective z
      exact ⟨i₀.app U w,(hqinl w).trans hw⟩
  · refine ⟨?_,?_,?_⟩
    · intro s t h
      apply hb.injective
      apply neg_inj.mp
      exact (hleft s).symm.trans
        ((congrArg (fun z : Γ(B ⊞ B,U) => p₀.app U z) h).trans (hleft t))
    · intro z
      constructor
      · intro hz
        obtain ⟨s,hs⟩ := hb.surjective (-(p₀.app U z))
        have h₀ : p₀.app U z = -(b.app U s) := by rw [hs,neg_neg]
        have hsum := (hdesc z).symm.trans hz
        have hneg : c.app U (-(b.app U s)) = -(c.app U (b.app U s)) :=
          map_neg (c.app U).hom _
        rw [h₀,hneg,← hcommv s] at hsum
        have h₁ : p₁.app U z = a.app U s :=
          hd.injective ((eq_neg_of_add_eq_zero_right hsum).trans (neg_neg _))
        exact ⟨s,hpair _ _ ((hleft s).trans h₀.symm) ((hright s).trans h₁.symm)⟩
      · rintro ⟨s,rfl⟩
        exact hkill s
    · intro z
      obtain ⟨w,hw⟩ := hd.surjective z
      exact ⟨i₁.app U w,(hqinr w).trans hw⟩

attribute [local instance] MvPolynomial.gradedAlgebra
abbrev J (K : Type u) [Field K] := Proj (EPIPaperISexticProj.grade K)
abbrev L (K : Type u) [Field K] (n : ℤ) : (J K).Modules :=
  Proj.twistingSheaf (EPIPaperISexticProj.grade K) n
abbrev O (K : Type u) [Field K] : (J K).Modules :=
  SheafOfModules.unit (J K).ringCatSheaf
abbrev B (K : Type u) [Field K] : (J K).Modules := L K (-2) ⊞ L K (-2)
abbrev P (K : Type u) [Field K] := MvPolynomial (Fin 2) K

abbrev shift4 (K : Type u) [Field K] (Q : P K)
    (hQ : Q ∈ EPIPaperISexticProj.grade K 2) : L K (-4) ⟶ L K (-2) :=
  signedHomogeneousShift (EPIPaperISexticProj.grade K) Q hQ (-4)
abbrev shift2 (K : Type u) [Field K] (Q : P K)
    (hQ : Q ∈ EPIPaperISexticProj.grade K 2) : L K (-2) ⟶ O K :=
  negativeHomogeneousMultiplication (EPIPaperISexticProj.grade K) Q hQ
def originalBinaryEulerLeft (K : Type u) [Field K] (Q₀ Q₁ : P K)
    (h₀ : Q₀ ∈ EPIPaperISexticProj.grade K 2) (h₁ : Q₁ ∈ EPIPaperISexticProj.grade K 2) :
    L K (-4) ⟶ B K :=
  biprod.lift (-(shift4 K Q₁ h₁)) (shift4 K Q₀ h₀)
def originalBinaryEulerRight (K : Type u) [Field K] (Q₀ Q₁ : P K)
    (h₀ : Q₀ ∈ EPIPaperISexticProj.grade K 2) (h₁ : Q₁ ∈ EPIPaperISexticProj.grade K 2) :
    B K ⟶ O K :=
  biprod.desc (shift2 K Q₀ h₀) (shift2 K Q₁ h₁)

theorem original_binary_quadratic_euler_shift_commute (K : Type u) [Field K]
    (Q₀ Q₁ : P K) (h₀ : Q₀ ∈ EPIPaperISexticProj.grade K 2)
    (h₁ : Q₁ ∈ EPIPaperISexticProj.grade K 2) :
    shift4 K Q₀ h₀ ≫ shift2 K Q₁ h₁ = shift4 K Q₁ h₁ ≫ shift2 K Q₀ h₀ := by
  let G := EPIPaperISexticProj.grade K
  apply Scheme.Modules.hom_ext
  intro V
  apply ConcreteCategory.hom_ext
  intro s
  change negativeHomogeneousMulLinear G Q₁ h₁ V
      ((signedHomogeneousShift G Q₀ h₀ (-4)).app V s) =
    negativeHomogeneousMulLinear G Q₀ h₀ V
      ((signedHomogeneousShift G Q₁ h₁ (-4)).app V s)
  refine Subtype.ext (funext fun x => HomogeneousLocalization.val_injective _ ?_)
  have hQ₀ : (homogeneousFrame G Q₀ h₀ V).val x = Localization.mk Q₀ 1 :=
    Proj.toTwistingSheaf_apply_apply (𝒜 := G) rfl V ⟨Q₀,h₀⟩ x
  have hQ₁ : (homogeneousFrame G Q₁ h₁ V).val x = Localization.mk Q₁ 1 :=
    Proj.toTwistingSheaf_apply_apply (𝒜 := G) rfl V ⟨Q₁,h₁⟩ x
  let s₀ : Γ(Proj.twistingSheaf G (-2),V) :=
    (signedHomogeneousShift G Q₀ h₀ (-4)).app V s
  let s₁ : Γ(Proj.twistingSheaf G (-2),V) :=
    (signedHomogeneousShift G Q₁ h₁ (-4)).app V s
  have hs₀ : s₀.val x = s.val x * Localization.mk Q₀ 1 :=
    signedHomogeneousShift_value G Q₀ h₀ (-4) V s (show V from x)
  have hs₁ : s₁.val x = s.val x * Localization.mk Q₁ 1 :=
    signedHomogeneousShift_value G Q₁ h₁ (-4) V s (show V from x)
  change ((negativeHomogeneousMulLinear G Q₁ h₁ V s₀).val (show V from x)).val =
    ((negativeHomogeneousMulLinear G Q₀ h₀ V s₁).val (show V from x)).val
  calc
    _ = s₀.val x * (homogeneousFrame G Q₁ h₁ V).val x :=
      negativeHomogeneousMulLinear_val G Q₁ h₁ V s₀ (show V from x)
    _ = (s.val x * Localization.mk Q₀ 1) * Localization.mk Q₁ 1 :=
      congrArg₂ (· * ·) hs₀ hQ₁
    _ = (s.val x * Localization.mk Q₁ 1) * Localization.mk Q₀ 1 := by ac_rfl
    _ = s₁.val x * (homogeneousFrame G Q₀ h₀ V).val x :=
      (congrArg₂ (· * ·) hs₁ hQ₀).symm
    _ = _ := (negativeHomogeneousMulLinear_val G Q₀ h₀ V s₁ (show V from x)).symm

theorem original_binary_quadratic_euler_shortExact (K : Type u) [Field K]
    (Q₀ Q₁ : P K) (h₀ : Q₀ ∈ EPIPaperISexticProj.grade K 2)
    (h₁ : Q₁ ∈ EPIPaperISexticProj.grade K 2)
    (hCover : Proj.basicOpen (EPIPaperISexticProj.grade K) Q₀ ⊔
        Proj.basicOpen (EPIPaperISexticProj.grade K) Q₁ = ⊤) :
    ∃ hz : originalBinaryEulerLeft K Q₀ Q₁ h₀ h₁ ≫
        originalBinaryEulerRight K Q₀ Q₁ h₀ h₁ = 0,
      (ShortComplex.mk (originalBinaryEulerLeft K Q₀ Q₁ h₀ h₁)
        (originalBinaryEulerRight K Q₀ Q₁ h₀ h₁) hz).ShortExact := by
  let G := EPIPaperISexticProj.grade K
  let f := originalBinaryEulerLeft K Q₀ Q₁ h₀ h₁
  let g := originalBinaryEulerRight K Q₀ Q₁ h₀ h₁
  let T := {V : (J K).Opens // V ≤ Proj.basicOpen G Q₀ ∨ V ≤ Proj.basicOpen G Q₁}
  let D : T → (J K).Opens := Subtype.val
  have hD : Opens.IsBasis (Set.range D) := by
    apply Opens.isBasis_iff_nbhd.mpr
    intro V x hx
    have hxCov : x ∈ Proj.basicOpen G Q₀ ⊔ Proj.basicOpen G Q₁ :=
      hCover.ge (Opens.mem_top x)
    rcases hxCov with hx₀ | hx₁
    · let U := V ⊓ Proj.basicOpen G Q₀
      exact ⟨U,⟨⟨U,Or.inl inf_le_right⟩,rfl⟩,⟨hx,hx₀⟩,inf_le_left⟩
    · let U := V ⊓ Proj.basicOpen G Q₁
      exact ⟨U,⟨⟨U,Or.inr inf_le_right⟩,rfl⟩,⟨hx,hx₁⟩,inf_le_left⟩
  have hLocal (v : T) : Function.Injective (f.app (D v)) ∧
      Function.Exact (f.app (D v)) (g.app (D v)) ∧
      Function.Surjective (g.app (D v)) := by
    have hU :
        (Function.Bijective ((shift4 K Q₀ h₀).app (D v)) ∧
          Function.Bijective ((shift2 K Q₀ h₀).app (D v))) ∨
        (Function.Bijective ((shift4 K Q₁ h₁).app (D v)) ∧
          Function.Bijective ((shift2 K Q₁ h₁).app (D v))) := by
      rcases v.property with hv | hv
      · exact Or.inl (original_binary_quadratic_euler_multiplication_bijective K Q₀ h₀ (D v) hv)
      · exact Or.inr (original_binary_quadratic_euler_multiplication_bijective K Q₁ h₁ (D v) hv)
    exact sectionwise_euler_exact (shift4 K Q₀ h₀) (shift4 K Q₁ h₁)
      (shift2 K Q₀ h₀) (shift2 K Q₁ h₁)
      (original_binary_quadratic_euler_shift_commute K Q₀ Q₁ h₀ h₁) (D v) hU
  have hz : f ≫ g = 0 := actual_native_basis_comp_zero f g D hD (fun v => (hLocal v).2.1)
  exact ⟨hz,actual_native_basis_shortExact (ShortComplex.mk f g hz) D hD
    (fun v => (hLocal v).1) (fun v => (hLocal v).2.1) (fun v => (hLocal v).2.2)⟩

end EPIPaperI.OriginalBinaryQuadraticEulerSequence
