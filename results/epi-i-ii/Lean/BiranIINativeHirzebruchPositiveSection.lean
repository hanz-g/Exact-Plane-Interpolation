import BiranIINativeHirzebruchNegativeSection

/-! The other actual split quotient O⊕O(h)→O(h) on the same native
Hirzebruch ruling. Its section pulls the actual tautological line
back to the original twisting line, not merely a line of some
numerical degree. -/
namespace BiranII.NativeHirzebruchPositiveSection
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.ProjectiveBundles
open TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.NativeHirzebruchSmoothRuling BiranII.NativeProjectiveRankOneIso
open BiranII.NativeHirzebruchNegativeSection
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

abbrev nativeHirzebruchPositiveQuotientTarget (k : Type u) [Field k] (h : ℕ) :
    QuasicoherentSheaf (projectiveLine k) :=
  nativeFixedRankQuasicoherent ((InvertibleSheaf.toFixedRankOne (projectiveLine k)).obj
    (nativeHirzebruchTwist k h))

def nativeHirzebruchPositiveQuotient (k : Type u) [Field k] (h : ℕ) :
    (nativeHirzebruchBundle k h).obj ⟶ (nativeHirzebruchPositiveQuotientTarget k h).obj :=
  let P := projectiveLine k
  let A := (InvertibleSheaf.toFixedRankOne P).obj (InvertibleSheaf.trivial P)
  let B := (InvertibleSheaf.toFixedRankOne P).obj (nativeHirzebruchTwist k h)
  let A₀ : P.Modules := A.obj.obj
  let B₀ : P.Modules := B.obj.obj
  (A.biprodObjIso B).hom ≫ (Limits.biprod.snd : A₀ ⊞ B₀ ⟶ B₀)

instance (k : Type u) [Field k] (h : ℕ) : Epi (nativeHirzebruchPositiveQuotient k h) := by
  let P := projectiveLine k
  let A := (InvertibleSheaf.toFixedRankOne P).obj (InvertibleSheaf.trivial P)
  let B := (InvertibleSheaf.toFixedRankOne P).obj (nativeHirzebruchTwist k h)
  let A₀ : P.Modules := A.obj.obj
  let B₀ : P.Modules := B.obj.obj
  change Epi ((A.biprodObjIso B).hom ≫ (Limits.biprod.snd : A₀ ⊞ B₀ ⟶ B₀))
  infer_instance

def nativeHirzebruchPositiveSection (k : Type u) [Field k] (h : ℕ) :
    projectiveLine k ⟶ nativeHirzebruchSurface k h := by
  let P := projectiveLine k
  let G := nativeHirzebruchPositiveQuotientTarget k h
  let F := nativeHirzebruchBundle k h
  let πG := projectiveBundle.projection P G.obj
  let _ : IsIso πG := actual_native_projective_rank_one_projection_iso
    ((InvertibleSheaf.toFixedRankOne P).obj (nativeHirzebruchTwist k h))
  exact inv πG ≫ nativeProjectiveQuotientMap F G (nativeHirzebruchPositiveQuotient k h)

theorem actual_native_hirzebruch_positive_quotient_section
    (k : Type u) [Field k] (h : ℕ) :
    let s := nativeHirzebruchPositiveSection k h
    s ≫ nativeHirzebruchRuling k h = 𝟙 (projectiveLine k) ∧ IsClosedImmersion s ∧
      LineBundleClass.pullback s
        (mk (projectiveBundle.twistingSheaf (projectiveLine k) (nativeHirzebruchBundle k h).obj 1)) =
      mk (nativeHirzebruchTwist k h) := by
  intro s
  let P := projectiveLine k
  let G := nativeHirzebruchPositiveQuotientTarget k h
  let F := nativeHirzebruchBundle k h
  let πG := projectiveBundle.projection P G.obj
  let πF := nativeHirzebruchRuling k h
  let _ : IsIso πG := actual_native_projective_rank_one_projection_iso
    ((InvertibleSheaf.toFixedRankOne P).obj (nativeHirzebruchTwist k h))
  let j := nativeProjectiveQuotientMap F G (nativeHirzebruchPositiveQuotient k h)
  have hs : s = inv πG ≫ j := rfl
  obtain ⟨hOver,hClosed,hTw⟩ := actual_native_projective_quotient_map F G
    (nativeHirzebruchPositiveQuotient k h)
  let _ : IsClosedImmersion j := hClosed
  have hL : mk (projectiveBundle.twistingSheaf P G.obj 1) =
      LineBundleClass.pullback πG (mk (nativeHirzebruchTwist k h)) :=
    actual_native_projective_invertible_twisting_class (nativeHirzebruchTwist k h)
  refine ⟨?_,?_,?_⟩
  · change s ≫ πF = 𝟙 P
    rw [hs,Category.assoc,hOver,IsIso.inv_hom_id]
  · rw [hs]
    infer_instance
  · rw [hs,← pullback_comp,hTw,hL,pullback_comp,IsIso.inv_hom_id,pullback_id]

end
end BiranII.NativeHirzebruchPositiveSection
