import BiranIINativeHirzebruchPositiveSection
import BiranIINativeSplitProjectiveQuotientDisjoint
import BiranIINativeHirzebruchSectionEuler
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct

/-! The two actual split-quotient sections of the very same native
Hirzebruch ruling are disjoint. The native first split inclusion
is a right inverse to the first quotient and is killed by the
second quotient. Apply the actual relative Proj disjointness
theorem; the positive section then pulls the negative section's
actual Cartier ideal back to the unit ideal. -/
namespace BiranII.NativeHirzebruchSplitSectionsDisjoint
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.ProjectiveBundles
open TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.NativeHirzebruchSmoothRuling BiranII.NativeProjectiveRankOneIso
open BiranII.NativeHirzebruchNegativeSection BiranII.NativeHirzebruchPositiveSection
open BiranII.NativeSplitProjectiveQuotientDisjoint
open BiranII.NativeHirzebruchSectionEuler BiranII.NativeHirzebruchCartierSection
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_hirzebruch_split_sections_disjoint
    (k : Type u) [Field k] (h : ℕ) :
    Disjoint (Set.range (nativeHirzebruchNegativeSection k h))
      (Set.range (nativeHirzebruchPositiveSection k h)) := by
  let P := projectiveLine k
  let A := (InvertibleSheaf.toFixedRankOne P).obj (InvertibleSheaf.trivial P)
  let B := (InvertibleSheaf.toFixedRankOne P).obj (nativeHirzebruchTwist k h)
  let A₀ : P.Modules := A.obj.obj
  let B₀ : P.Modules := B.obj.obj
  let F := nativeHirzebruchBundle k h
  let G := nativeHirzebruchQuotientTarget k
  let H := nativeHirzebruchPositiveQuotientTarget k h
  let q := nativeHirzebruchNegativeQuotient k h
  let r := nativeHirzebruchPositiveQuotient k h
  let i : (G.obj : P.Modules) ⟶ F.obj :=
    (Limits.biprod.inl : A₀ ⟶ A₀ ⊞ B₀) ≫ (A.biprodObjIso B).inv
  have hq : i ≫ q = 𝟙 (G.obj : P.Modules) := by
    change ((Limits.biprod.inl : A₀ ⟶ A₀ ⊞ B₀) ≫ (A.biprodObjIso B).inv) ≫
        ((A.biprodObjIso B).hom ≫ (Limits.biprod.fst : A₀ ⊞ B₀ ⟶ A₀)) = 𝟙 A₀
    rw [Category.assoc,Iso.inv_hom_id_assoc,biprod.inl_fst]
  have hr : i ≫ r = 0 := by
    change ((Limits.biprod.inl : A₀ ⟶ A₀ ⊞ B₀) ≫ (A.biprodObjIso B).inv) ≫
        ((A.biprodObjIso B).hom ≫ (Limits.biprod.snd : A₀ ⊞ B₀ ⟶ B₀)) = 0
    rw [Category.assoc,Iso.inv_hom_id_assoc,biprod.inl_snd]
  let _ : Epi q := inferInstanceAs (Epi (nativeHirzebruchNegativeQuotient k h))
  let _ : Epi r := inferInstanceAs (Epi (nativeHirzebruchPositiveQuotient k h))
  have hD := actual_native_split_projective_quotient_maps_disjoint F G H q r i hq hr
  let πG := projectiveBundle.projection P G.obj
  let πH := projectiveBundle.projection P H.obj
  let _ : IsIso πG := actual_native_projective_rank_one_projection_iso A
  let _ : IsIso πH := actual_native_projective_rank_one_projection_iso B
  refine hD.mono ?_ ?_
  · rintro _ ⟨x,rfl⟩
    exact ⟨(inv πG) x,rfl⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨(inv πH) x,rfl⟩

theorem actual_native_hirzebruch_positive_restrict_negative
    (k : Type u) [Field k] (h : ℕ) :
    let s := nativeHirzebruchNegativeSection k h
    let t := nativeHirzebruchPositiveSection k h
    let hs := (actual_native_hirzebruch_negative_quotient_section k h).1
    LineBundleClass.pullback t (nativeHirzebruchSectionClass k h s hs) = 1 := by
  intro s t hs
  let P := projectiveLine k
  let X := nativeHirzebruchSurface k h
  let I := s.ker
  let hI : I.IsEffectiveCartier := (actual_native_hirzebruch_section_cartier k h s hs).2.1
  let _ : IsClosedImmersion s := (actual_native_hirzebruch_negative_quotient_section k h).2.1
  have hD : Disjoint (Set.range s) (Set.range t) :=
    actual_native_hirzebruch_split_sections_disjoint k h
  have hSupport : (I.support : Set X) = Set.range s :=
    s.support_ker.trans s.isClosedEmbedding.isClosed_range.closure_eq
  have hTop : I.comap t = ⊤ := by
    apply (I.comap_eq_top_iff t).2
    apply top_unique
    intro x _
    change t x ∉ (I.support : Set X)
    rw [hSupport]
    exact fun hx => (Set.disjoint_left.mp hD) hx ⟨x,rfl⟩
  let hJ : (I.comap t).IsEffectiveCartier :=
    hTop.symm ▸ Scheme.IdealSheafData.isEffectiveCartier_top P
  have hMk : mk hJ.toInvertibleSheaf =
      mk (Scheme.IdealSheafData.isEffectiveCartier_top P).toInvertibleSheaf := by
    have hSheaf : (I.comap t).sheaf = (⊤ : P.IdealSheafData).sheaf :=
      congrArg (fun J : P.IdealSheafData => J.sheaf) hTop
    exact mk_eq_mk_iff.mpr ⟨eqToIso hJ.toInvertibleSheaf_obj ≪≫ eqToIso hSheaf ≪≫
      eqToIso (Scheme.IdealSheafData.isEffectiveCartier_top P).toInvertibleSheaf_obj.symm⟩
  have hCl : mk hJ.toInvertibleSheaf = 1 := hMk.trans mk_toInvertibleSheaf_top
  change LineBundleClass.pullback t (mk hI.toInvertibleSheaf)⁻¹ = 1
  rw [pullback_inv,hI.pullback_mk_toInvertibleSheaf hJ,hCl,inv_one]

end
end BiranII.NativeHirzebruchSplitSectionsDisjoint
