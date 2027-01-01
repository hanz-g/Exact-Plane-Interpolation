import BiranIINativeThreeReesLaurentFraction
import BiranIIOriginalTauFirstPlaneLabels
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.Ideal.Maps

/-! The actual purely algebraic transport used by the original marked
coordinate chart: the given ring equivalence E, given flat coordinate
map F, given ideal equality and given flat further map r determine the
literal same origin ideal extension. No scheme telescope or new mark. -/
namespace BiranII.NativeFlatOriginIdealExtension
open BiranII.NativeThreeReesLaurentFraction BiranII.OriginalTauFirstPlaneLabels
set_option autoImplicit false
noncomputable section
universe u

private theorem renamed_origin_ideal (k : Type u) [Field k] :
    (origin k).map (MvPolynomial.renameEquiv k tauFirstPlaneLabelEquiv.symm).toRingHom =
      Ideal.span (MvPolynomial.X '' (Set.univ : Set (Option (Fin 2)))) := by
  let e := tauFirstPlaneLabelEquiv.symm
  let E := MvPolynomial.renameEquiv k e
  change (Ideal.span (Set.range (MvPolynomial.X : Fin 3 → base k))).map E.toRingHom = _
  rw [Ideal.map_span]
  apply congrArg Ideal.span
  ext z
  constructor
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    refine ⟨e i,Set.mem_univ _,?_⟩
    exact (MvPolynomial.rename_X e i).symm
  · rintro ⟨i,_,rfl⟩
    refine ⟨MvPolynomial.X (e.symm i),⟨e.symm i,rfl⟩,?_⟩
    change MvPolynomial.rename e (MvPolynomial.X (e.symm i)) = MvPolynomial.X i
    rw [MvPolynomial.rename_X,Equiv.apply_symm_apply]


theorem actual_native_flat_origin_ideal_extension
    (k A B C : Type u) [Field k] [CommRing A] [CommRing B] [CommRing C]
    (E : B ≃+* A) (F : MvPolynomial (Option (Fin 2)) k →+* A)
    (hF : F.Flat) (K : Ideal B)
    (hK : K.map E.toRingHom =
      (Ideal.span (MvPolynomial.X '' (Set.univ : Set (Option (Fin 2))))).map F)
    (r : B →+* C) (hr : r.Flat) :
    ∃ f : base k →+* C, f.Flat ∧ (origin k).map f = K.map r := by
  let e : base k →+* MvPolynomial (Option (Fin 2)) k :=
    (MvPolynomial.renameEquiv k tauFirstPlaneLabelEquiv.symm).toRingHom
  let g : A →+* C := r.comp E.symm.toRingHom
  let h : MvPolynomial (Option (Fin 2)) k →+* C := g.comp F
  let f : base k →+* C := h.comp e
  have he : e.Flat :=
    RingHom.Flat.of_bijective (f := e) (MvPolynomial.renameEquiv k tauFirstPlaneLabelEquiv.symm).bijective
  have hEs : E.symm.toRingHom.Flat :=
    RingHom.Flat.of_bijective (f := E.symm.toRingHom) E.symm.bijective
  have hg : g.Flat := RingHom.Flat.comp (f := E.symm.toRingHom) (g := r) hEs hr
  have hh : h.Flat := RingHom.Flat.comp (f := F) (g := g) hF hg
  have hf : f.Flat := RingHom.Flat.comp (f := e) (g := h) he hh
  have hInv : E.symm.toRingHom.comp E.toRingHom = RingHom.id B :=
    RingHom.ext E.symm_apply_apply
  have hJ : (origin k).map f = K.map r := by
    change (origin k).map (((r.comp E.symm.toRingHom).comp F).comp e) = K.map r
    rw [← Ideal.map_map,← Ideal.map_map,← Ideal.map_map,renamed_origin_ideal k,
      ← hK,Ideal.map_map (I := K) E.toRingHom E.symm.toRingHom,hInv,Ideal.map_id]
  exact ⟨f,hf,hJ⟩

end
end BiranII.NativeFlatOriginIdealExtension
