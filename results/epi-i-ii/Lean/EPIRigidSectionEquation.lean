import EPIActualNormalSystem
import EPIThickeningCentralDivisor

/-! The actual chosen equation generates the kernel of restriction.
This fixes its normalization for subsequent boundary comparisons. -/
namespace EPI.ActualNormalConnecting
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication BiranII.NativeClosedIdealLineExact
open scoped AlgebraicGeometry

set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))] {M : X.Modules}

theorem scale_generator (s : Γ(M,⊤)) (hs : s ≠ 0) (h : finrank k Γ(M,⊤) = 1)
    (t : unitLine X ⟶ M) [Mono t] :
    ∃ e : unitLine X ≅ unitLine X, e.hom ≫ t = M.unitHomEquivTop.symm s := by
  have ht : M.unitHomEquivTop t ≠ 0 := by
    intro h0
    have z : t = 0 := M.unitHomEquivTop.injective (h0.trans M.unitHomEquivTop_zero.symm)
    have q : 𝟙 (unitLine X) = 0 := (cancel_mono t).mp (by rw [Category.id_comp,zero_comp,z])
    let f : unitLine X ⟶ M := M.unitHomEquivTop.symm s
    have r : f = 0 := by rw [← Category.id_comp f,q,zero_comp]
    exact hs ((M.unitHomEquivTop.apply_symm_apply s).symm.trans
      ((congrArg M.unitHomEquivTop r).trans M.unitHomEquivTop_zero))
  have he := (finrank_eq_one_iff_of_ne_zero (M.unitHomEquivTop t) ht).mp h
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp
    (show s ∈ Submodule.span k {M.unitHomEquivTop t} from he.symm ▸ Submodule.mem_top)
  have hn : a ≠ 0 := by rintro rfl; exact hs (ha.symm.trans (zero_smul _ _))
  let u := (isUnit_iff_ne_zero.mpr hn).map (baseRingToGlobalSections k X)
  have hi := isIso_globalSectionsSmul_units (unitLine X) u.unit
  refine ⟨asIso ((unitLine X).globalSectionsSmul ↑u.unit),M.unitHomEquivTop.injective ?_⟩
  rw [asIso_hom,globalSectionsSmul_naturality]
  refine (unitHomEquivTop_comp _ t (M.globalSectionsSmul ↑u.unit)).trans ?_
  exact (globalSectionsSmul_app_top_apply M _ _).trans
    (ha.trans (M.unitHomEquivTop.apply_symm_apply s).symm)

theorem Realized.equation [IsIntegral X] (C : Realized k M) :
    ∃ z, (ShortComplex.mk (M.unitHomEquivTop.symm C.section₀)
      (nativePushPullLineUnit C.ideal.subschemeι M) z).ShortExact := by
  obtain ⟨b⟩ := (divisor C.frames C.nz).2
  obtain ⟨v,h⟩ := actual_native_closed_ideal_line_shortExact C.ideal M C.frames
  let g := nativeIdealLineMultiplication C.ideal M
  let p := nativePushPullLineUnit C.ideal.subschemeι M
  have hm : Mono g := h.mono_f
  obtain ⟨e,he⟩ := scale_generator C.section₀ C.nz C.rank (b.inv ≫ g)
  let f : unitLine X ⟶ M := M.unitHomEquivTop.symm C.section₀
  have w : f ≫ p = 0 := by
    change e.hom ≫ b.inv ≫ g = f at he
    rw [← he,Category.assoc,Category.assoc,show g ≫ p = 0 from v,comp_zero,comp_zero]
  refine ⟨w,ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk (S₁ := ShortComplex.mk f p w) (S₂ := ShortComplex.mk g p v)
      (e ≪≫ b.symm) (Iso.refl _) (Iso.refl _) ?_ ?_).symm h⟩
  · exact ((Category.assoc _ _ g).trans he).trans (Category.comp_id _).symm
  · exact (Category.id_comp p).trans (Category.comp_id p).symm

end
end EPI.ActualNormalConnecting
