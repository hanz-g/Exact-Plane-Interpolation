import EPIOneMarkedReesPrincipalGamma
import Mathlib.RingTheory.Localization.Algebra

/-! The original one-mark weighted ideal on every actual base principal open.
This uses the qcqs localization of actual sections and localization of a genuine
closed-subscheme kernel, not a second Rees equalizer. -/

open AlgebraicGeometry CategoryTheory HomogeneousLocalization Opposite TopologicalSpace
open scoped AlgebraicGeometry

namespace EPIOneMarkedRees.IdealSections.Principal
noncomputable section
variable {K : Type*} [Field K]

/-- Localizing actual section maps on qcqs schemes commutes with taking their kernels. -/
private theorem actual_basicOpen_kernel {X Y : Scheme} [CompactSpace X] [CompactSpace Y]
    [QuasiSeparatedSpace X] [QuasiSeparatedSpace Y] (f : X ⟶ Y) (c : Γ(Y, ⊤)) :
    RingHom.ker (f.app (Y.basicOpen c)).hom =
      (RingHom.ker f.appTop.hom).map (Y.presheaf.map (homOfLE (Y.basicOpen_le c)).op).hom := by
  let U : Y.Opens := Y.basicOpen c
  let V : X.Opens := X.basicOpen (f.appTop c)
  let yr : Γ(Y, ⊤) ⟶ Γ(Y, U) := Y.presheaf.map (homOfLE (Y.basicOpen_le c)).op
  let xr : Γ(X, ⊤) ⟶ Γ(X, V) := X.presheaf.map (homOfLE (X.basicOpen_le (f.appTop c))).op
  have e : f ⁻¹ᵁ U = V := Scheme.preimage_basicOpen_top f c
  let tr : Γ(X, f ⁻¹ᵁ U) ⟶ Γ(X, V) := X.presheaf.map (eqToHom e.symm).op
  let q : Γ(Y, U) ⟶ Γ(X, V) := f.app U ≫ tr
  let := (show Algebra Γ(Y, ⊤) Γ(Y, U) from Scheme.algebra_section_section_basicOpen c)
  let := (show Algebra Γ(X, ⊤) Γ(X, V) from Scheme.algebra_section_section_basicOpen (f.appTop c))
  let := (show IsLocalization.Away c Γ(Y, U) from
    isLocalization_basicOpen_of_qcqs (U := ⊤) CompactSpace.isCompact_univ isQuasiSeparated_univ c)
  let := (show IsLocalization.Away (f.appTop c) Γ(X, V) from
    isLocalization_basicOpen_of_qcqs (U := ⊤) CompactSpace.isCompact_univ isQuasiSeparated_univ
      (f.appTop c))
  have hn : yr ≫ f.app U ≫ tr = f.appTop ≫ xr := by
    change Y.presheaf.map (homOfLE (Y.basicOpen_le c)).op ≫ f.app U ≫
        X.presheaf.map (eqToHom e.symm).op =
      f.appTop ≫ X.presheaf.map (homOfLE (X.basicOpen_le (f.appTop c))).op
    rw [f.naturality_assoc, ← Functor.map_comp]
    exact congrArg (fun h : op (⊤ : X.Opens) ⟶ op V => f.appTop ≫ X.presheaf.map h)
      (Subsingleton.elim _ _)
  let g : Γ(Y, U) →+* Γ(X, V) :=
    IsLocalization.Away.map Γ(Y, U) Γ(X, V) f.appTop.hom c
  have hg : q.hom = g := by
    apply IsLocalization.ringHom_ext (Submonoid.powers c)
    apply RingHom.ext
    intro x
    change tr.hom ((f.app U).hom (yr.hom x)) = g (algebraMap Γ(Y, ⊤) Γ(Y, U) x)
    have hmap : g (algebraMap Γ(Y, ⊤) Γ(Y, U) x) = xr.hom (f.appTop.hom x) := by
      unfold g IsLocalization.Away.map
      exact IsLocalization.map_eq _ x
    exact (ConcreteCategory.congr_hom hn x).trans hmap.symm
  have ht : IsIso tr := by
    change IsIso (X.presheaf.map (eqToHom e.symm).op)
    infer_instance
  have htr : Function.Injective tr.hom := (ConcreteCategory.bijective_of_isIso tr).1
  have hkerQ : RingHom.ker q.hom = RingHom.ker (f.app U).hom := by
    ext z
    change tr.hom ((f.app U).hom z) = 0 ↔ (f.app U).hom z = 0
    exact map_eq_zero_iff _ htr
  have hkerG : RingHom.ker g =
      (RingHom.ker f.appTop.hom).map (algebraMap Γ(Y, ⊤) Γ(Y, U)) :=
    IsLocalization.ker_map (S := Γ(Y, U)) Γ(X, V) f.appTop.hom
      (Submonoid.map_powers f.appTop.hom c)
  exact hkerQ.symm.trans ((congrArg RingHom.ker hg).trans hkerG)

/-- The actual global ideal image previously described by the unique coefficient readback. -/
private theorem weighted_top_sections_map (p : K × K) (m : ℕ) :
    (weightedIdealSheaf p m).sections ⊤ = (markedIdeal p ^ m).map (topCoeff p) := by
  refine le_antisymm ?_ ?_
  · intro s hs
    obtain ⟨t, ⟨ht, rfl⟩, _⟩ := (actual_topIdeal_unique_base p m s).mp hs
    exact Ideal.mem_map_of_mem _ ht
  · exact Ideal.map_le_iff_le_comap.mpr fun t ht => topCoeff_mem_weighted p m t ht

def localizedWeight (p : K × K) (m : ℕ) (d : R K) : Ideal (Localization.Away d) :=
  (markedIdeal p ^ m).map (algebraMap (R K) (Localization.Away d))

theorem actual_weighted_principal_sections (p : K × K) (m : ℕ) (d : R K) :
    (weightedIdealSheaf p m).sections (gammaPrincipal p d) =
      (localizedWeight p m d).map (localizedCoeff p d) := by
  let I := weightedIdealSheaf p m
  let := rees_compact p
  let := rees_quasiSeparated p
  let := (show CompactSpace I.subscheme from I.subschemeι.isClosedEmbedding.compactSpace)
  let := (show QuasiSeparatedSpace I.subscheme from quasiSeparatedSpace_of_quasiSeparated I.subschemeι)
  have hk : (weightedIdealSheaf p m).sections (gammaPrincipal p d) =
      ((weightedIdealSheaf p m).sections ⊤).map
        ((ReesScheme p).presheaf.map (homOfLE ((ReesScheme p).basicOpen_le (topCoeff p d))).op).hom :=
    actual_basicOpen_kernel I.subschemeι (topCoeff p d)
  rw [hk, weighted_top_sections_map]
  simp only [localizedWeight, Ideal.map_map]
  apply congrArg (fun ψ : R K →+* GammaAway p d => (markedIdeal p ^ m).map ψ)
  apply RingHom.ext
  intro t
  exact (localizedCoeff_on_base p d t).symm

theorem actual_weighted_principal_unique (p : K × K) (m : ℕ) (d : R K) (s : GammaAway p d) :
    s ∈ (weightedIdealSheaf p m).sections (gammaPrincipal p d) ↔
      ∃! t : Localization.Away d, t ∈ localizedWeight p m d ∧ localizedCoeff p d t = s := by
  rw [actual_weighted_principal_sections]
  let hb := localizedCoeff_bijective p d
  constructor
  · intro hs
    obtain ⟨t, ht⟩ := (Ideal.mem_map_iff_of_surjective (localizedCoeff p d) hb.2).mp hs
    exact ⟨t, ht, fun u hu => hb.1 (hu.2.trans ht.2.symm)⟩
  · rintro ⟨t, ⟨ht, rfl⟩, _⟩
    exact Ideal.mem_map_of_mem _ ht

/-- Transport the canonical localized coefficient through the actual equality of opens. -/
def localizedCoeffPreimage (p : K × K) (d : R K) :
    Localization.Away d →+* Γ(ReesScheme p, principalPreimage p d) :=
  ((ReesScheme p).presheaf.map
    (eqToHom (congrArg op (gammaPrincipal_eq_preimage p d)))).hom.comp (localizedCoeff p d)

private theorem transport_sections_unique {A : Type*} [CommRing A] {Y : Scheme}
    (I : Y.IdealSheafData) {U V : Y.Opens} (e : U = V)
    (J : Ideal A) (φ : A →+* Γ(Y, U))
    (h : ∀ s : Γ(Y, U), s ∈ I.sections U ↔ ∃! t : A, t ∈ J ∧ φ t = s)
    (s : Γ(Y, V)) :
    s ∈ I.sections V ↔ ∃! t : A,
      t ∈ J ∧ ((Y.presheaf.map (eqToHom (congrArg op e))).hom.comp φ) t = s := by
  subst V
  simpa using h s

theorem actual_preimage_principal_weighted_unique (p : K × K) (m : ℕ) (d : R K)
    (s : Γ(ReesScheme p, principalPreimage p d)) :
    s ∈ (weightedIdealSheaf p m).sections (principalPreimage p d) ↔
      ∃! t : Localization.Away d, t ∈ localizedWeight p m d ∧ localizedCoeffPreimage p d t = s :=
  transport_sections_unique (weightedIdealSheaf p m) (gammaPrincipal_eq_preimage p d)
    (localizedWeight p m d) (localizedCoeff p d) (actual_weighted_principal_unique p m d) s

end
end EPIOneMarkedRees.IdealSections.Principal
