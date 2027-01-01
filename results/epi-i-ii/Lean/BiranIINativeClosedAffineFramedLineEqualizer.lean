import BiranIIClosedSubschemeAffineFiniteSectionEqualizer
import BiranIINativeClosedLineFramedRestriction

/-! On an actual affine common frame the originally pulled line
sections satisfy the finite closed affine equalizer, literally.
Cofinality of the frames is a separate global geometric input. -/
namespace BiranII.NativeClosedAffineFramedLineEqualizer
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open BiranII.NativeClosedLineDiagram BiranII.NativeClosedLineFramedRestriction
open BiranII.ClosedSubschemeAffineSectionEqualizer
open BiranII.ClosedSubschemeAffineFiniteSectionEqualizer
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

theorem actual_closed_affine_finite_framed_line_equalizer
    {X : Scheme.{u}} {ι : Type w} [Finite ι] (I : X.IdealSheafData)
    (J : ι → X.IdealSheafData) (h : Pairwise (fun i j => J i ⊔ J j = ⊤))
    (M : X.Modules) (U : X.affineOpens) (s : Γ(M,U.val))
    (hFrame : ∀ K : X.IdealSheafData,
      Function.Bijective (actualClosedLineFramedValue K M U s)) :
    let D := ⨅ i, J i
    let A := (actualClosedLineRestriction (show I ⊓ D ≤ I from inf_le_left) M).app U.val
    let B (i : ι) :=
      (actualClosedLineRestriction ((show I ⊓ D ≤ D from inf_le_right).trans (iInf_le J i)) M).app U.val
    let C (i : ι) := (actualClosedLineRestriction (show I ≤ I ⊔ J i from le_sup_left) M).app U.val
    let E (i : ι) := (actualClosedLineRestriction (show J i ≤ I ⊔ J i from le_sup_right) M).app U.val
    Function.Injective (fun z => (A z,fun i => B i z)) ∧
      ∀ (x : Γ(nativePushPullLine I.subschemeι M,U.val))
        (y : ∀ i : ι, Γ(nativePushPullLine (J i).subschemeι M,U.val)),
        (∀ i, C i x = E i (y i)) ↔
          ∃ z : Γ(nativePushPullLine (I ⊓ D).subschemeι M,U.val),
            A z = x ∧ ∀ i, B i z = y i := by
  intro D A B C E
  let T := I ⊓ D
  let v (K : X.IdealSheafData) := actualClosedLineFramedValue K M U s
  let l : T ≤ I := inf_le_left
  let q (i : ι) : T ≤ J i := (show T ≤ D from inf_le_right).trans (iInf_le J i)
  let c (i : ι) : I ≤ I ⊔ J i := le_sup_left
  let e (i : ι) : J i ≤ I ⊔ J i := le_sup_right
  have hEq := actual_closed_finite_union_affine_section_equalizer I J h U
  have hA (z : ClosedSections T U) : A (v T z) = v I (closedNativeRestriction l U z) :=
    actual_closed_line_framed_value_restrict l M U s z
  have hB (i : ι) (z : ClosedSections T U) : B i (v T z) = v (J i) (closedNativeRestriction (q i) U z) :=
    actual_closed_line_framed_value_restrict (q i) M U s z
  have hC (i : ι) (z : ClosedSections I U) : C i (v I z) = v (I ⊔ J i) (closedNativeRestriction (c i) U z) :=
    actual_closed_line_framed_value_restrict (c i) M U s z
  have hE (i : ι) (z : ClosedSections (J i) U) :
      E i (v (J i) z) = v (I ⊔ J i) (closedNativeRestriction (e i) U z) :=
    actual_closed_line_framed_value_restrict (e i) M U s z
  constructor
  · intro z z' he
    obtain ⟨x,rfl⟩ := (hFrame T).2 z
    obtain ⟨x',rfl⟩ := (hFrame T).2 z'
    apply congrArg (v T)
    apply hEq.1
    refine Prod.ext ((hFrame I).1 ?_) (funext fun i => (hFrame (J i)).1 ?_)
    · exact (hA x).symm.trans ((congrArg Prod.fst he).trans (hA x'))
    · exact (hB i x).symm.trans ((congrFun (congrArg Prod.snd he) i).trans (hB i x'))
  · intro x y
    obtain ⟨rx,rfl⟩ := (hFrame I).2 x
    let ry (i : ι) : ClosedSections (J i) U :=
      (Equiv.ofBijective (v (J i)) (hFrame (J i))).symm (y i)
    have hry (i : ι) : v (J i) (ry i) = y i :=
      (Equiv.ofBijective (v (J i)) (hFrame (J i))).apply_symm_apply (y i)
    constructor
    · intro he
      have hh (i : ι) : closedNativeRestriction (c i) U rx = closedNativeRestriction (e i) U (ry i) :=
        (hFrame (I ⊔ J i)).1 ((hC i rx).symm.trans
          ((he i).trans ((congrArg (fun u => E i u) (hry i).symm).trans (hE i (ry i)))))
      obtain ⟨z,hAz,hBz⟩ := (hEq.2 rx ry).mp hh
      exact ⟨v T z,(hA z).trans (congrArg (v I) hAz),
        fun i => (hB i z).trans ((congrArg (v (J i)) (hBz i)).trans (hry i))⟩
    · rintro ⟨z,hAz,hBz⟩ i
      obtain ⟨rz,rfl⟩ := (hFrame T).2 z
      have hAz' := (hFrame I).1 ((hA rz).symm.trans hAz)
      have hBz' (j : ι) := (hFrame (J j)).1 ((hB j rz).symm.trans ((hBz j).trans (hry j).symm))
      have hh := (hEq.2 rx ry).mpr ⟨rz,hAz',hBz'⟩ i
      exact (hC i rx).trans ((congrArg (v (I ⊔ J i)) hh).trans
        ((hE i (ry i)).symm.trans (congrArg (fun u => E i u) (hry i))))

end
end BiranII.NativeClosedAffineFramedLineEqualizer
