import EPINativeRationalChainPeel
import BiranIINativeIsoUniversalQuotientLift
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Basic

/-! H¹ of an actual finite rational chain, read directly on its
ordered closed component ideals in the same ambient scheme.
Choose the order starting at the possible unique negative-degree
component and attach each subsequent nonnegative component through
its actual single rational endpoint. The original component ideals,
schematic intersections, and line are not replaced by dimension data. -/
namespace EPI.NativeRationalChainHOne
open CategoryTheory AlgebraicGeometry
open Scheme.Modules Scheme.IdealSheafData
open EPI.NativeRationalChainPeel BiranII.NativeIsoUniversalQuotientLift
open TauCeti.AlgebraicGeometry (InvertibleSheaf cohomologyPushforwardIso)
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

def nativeRationalChainMeet {X : Scheme.{u}} (I : X.IdealSheafData)
    (J : ℕ → X.IdealSheafData) : ℕ → X.IdealSheafData
  | 0 => I
  | n + 1 => nativeRationalChainMeet I J n ⊓ J n

theorem actual_native_rational_chain_HOne_zero
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (I : X.IdealSheafData) (J : ℕ → X.IdealSheafData)
    (m : ℕ) (L : InvertibleSheaf X)
    (hWhole : nativeRationalChainMeet I J m = ⊥)
    (h0Proper : IsProper (I.subschemeι ≫ (X ↘ Spec (.of k))))
    (h0Smooth : SmoothOfRelativeDimension 1 (I.subschemeι ≫ (X ↘ Spec (.of k))))
    (h0Connected : GeometricallyConnected (I.subschemeι ≫ (X ↘ Spec (.of k))))
    (h0Genus : let _ : I.subscheme.Over (Spec (.of k)) := ⟨I.subschemeι ≫ (X ↘ Spec (.of k))⟩
      Module.finrank k (Cohomology (InvertibleSheaf.trivial I.subscheme).obj 1) = 0)
    (h0Degree : let _ : I.subscheme.Over (Spec (.of k)) := ⟨I.subschemeι ≫ (X ↘ Spec (.of k))⟩
      (-1 : ℤ) ≤ ((InvertibleSheaf.pullback I.subschemeι).obj L).eulerDegree k)
    (hProper : ∀ n < m, IsProper ((J n).subschemeι ≫ (X ↘ Spec (.of k))))
    (hSmooth : ∀ n < m, SmoothOfRelativeDimension 1 ((J n).subschemeι ≫ (X ↘ Spec (.of k))))
    (hConnected : ∀ n < m, GeometricallyConnected ((J n).subschemeι ≫ (X ↘ Spec (.of k))))
    (hGenus : ∀ n < m,
      let _ : (J n).subscheme.Over (Spec (.of k)) := ⟨(J n).subschemeι ≫ (X ↘ Spec (.of k))⟩
      Module.finrank k (Cohomology (InvertibleSheaf.trivial (J n).subscheme).obj 1) = 0)
    (hDegree : ∀ n < m,
      let _ : (J n).subscheme.Over (Spec (.of k)) := ⟨(J n).subschemeι ≫ (X ↘ Spec (.of k))⟩
      0 ≤ ((InvertibleSheaf.pullback (J n).subschemeι).obj L).eulerDegree k)
    (hMark : ∀ n < m, ∃ (s : Spec (.of k) ⟶ (J n).subscheme),
      s ≫ ((J n).subschemeι ≫ (X ↘ Spec (.of k))) = 𝟙 _ ∧
      ∃ e : (nativeRationalChainMeet I J n ⊔ J n).subscheme ≅ s.ker.subscheme,
        e.hom ≫ s.ker.subschemeι =
          inclusion (show J n ≤ nativeRationalChainMeet I J n ⊔ J n from le_sup_right)) :
    Subsingleton (Cohomology L.obj 1) := by
  have hBase : Subsingleton (Cohomology ((Scheme.Modules.pullback I.subschemeι).obj L.obj) 1) := by
    let : I.subscheme.Over (Spec (.of k)) := ⟨I.subschemeι ≫ (X ↘ Spec (.of k))⟩
    let : IsProper (I.subscheme ↘ Spec (.of k)) := h0Proper
    let : SmoothOfRelativeDimension 1 (I.subscheme ↘ Spec (.of k)) := h0Smooth
    let : GeometricallyConnected (I.subscheme ↘ Spec (.of k)) := h0Connected
    let L0 := (InvertibleSheaf.pullback I.subschemeι).obj L
    have hGen : Module.finrank k (Cohomology (InvertibleSheaf.trivial I.subscheme).obj 1) = 0 :=
      h0Genus
    have hd : -1 ≤ L0.eulerDegree k := h0Degree
    have hgt : 2 * (Module.finrank k (Cohomology (InvertibleSheaf.trivial I.subscheme).obj 1) : ℤ) - 2 <
        L0.eulerDegree k := by
      rw [hGen]
      omega
    rw [← InvertibleSheaf.pullback_obj_obj I.subschemeι L]
    exact InvertibleSheaf.subsingleton_cohomology_one_of_smooth_of_two_mul_genus_sub_two_lt_eulerDegree L0 hgt
  have hPrefix (n : ℕ) (hn : n ≤ m) : Subsingleton
      (Cohomology ((Scheme.Modules.pullback (nativeRationalChainMeet I J n).subschemeι).obj L.obj) 1) := by
    induction n with
    | zero => exact hBase
    | succ n ih =>
      have hlt : n < m := by omega
      let : (J n).subscheme.Over (Spec (.of k)) := ⟨(J n).subschemeι ≫ (X ↘ Spec (.of k))⟩
      let : IsProper ((J n).subscheme ↘ Spec (.of k)) := hProper n hlt
      let : SmoothOfRelativeDimension 1 ((J n).subscheme ↘ Spec (.of k)) := hSmooth n hlt
      let : GeometricallyConnected ((J n).subscheme ↘ Spec (.of k)) := hConnected n hlt
      have hOld := ih (Nat.le_of_lt hlt)
      obtain ⟨s, hs, e, he⟩ := hMark n hlt
      exact actual_native_rational_end_peel_HOne k (nativeRationalChainMeet I J n) (J n) L
        (hGenus n hlt) s hs e he hOld (hDegree n hlt)
  let K := nativeRationalChainMeet I J m
  let : IsIso K.subschemeι := (Scheme.isIso_subschemeι_iff_eq_bot K).mpr hWhole
  let e : K.subscheme ≅ X := asIso K.subschemeι
  let B := (Scheme.Modules.pullback K.subschemeι).obj L.obj
  let : Subsingleton (Cohomology B 1) := hPrefix m le_rfl
  have hPush : Subsingleton (Cohomology ((Scheme.Modules.pushforward K.subschemeι).obj B) 1) :=
    (cohomologyPushforwardIso K.subschemeι B 1).addCommGroupIsoToAddEquiv.injective.subsingleton
  let eM : L.obj ≅ (Scheme.Modules.pushforward K.subschemeι).obj B :=
    nativeActualIsoPushPullUnit e L.obj
  exact (Scheme.Modules.subsingleton_cohomology_congr eM 1).mpr hPush

end
end EPI.NativeRationalChainHOne
