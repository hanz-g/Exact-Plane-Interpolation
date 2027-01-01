import EPIPaperICommonNestedStalkPull094
import EPIPaperICommonNestedDifferential094
import EPIEllipticExtensionRepack

/-! I 2.6. Actual short conormal sequence for any closed immersion with a smooth source. -/

namespace EPI.Incidence.NormalDirections.Nested
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting EPI.ExtRow
open EPI.Incidence.NormalDirections.Tangent
open TauCeti.AlgebraicGeometry (cotangentMap cotangentMap_comp)
open TauCeti.AlgebraicGeometry (FiniteLocallyFreeSheaf)
open scoped AlgebraicGeometry
universe u
variable {X Y Z : Scheme.{u}}

section
/-! Paper I, Proposition 2.6. Agreement with the intrinsic differential, without changing the central scheme. -/
variable {A B M : X.Modules}

theorem transfer (D : ShortComplex X.Modules) (s : D.ShortExact)
    (a : D.X₁ ≅ A) (m : D.X₂ ≅ M) (b : D.X₃ ≅ B)
    (i : A ⟶ M) (p : M ⟶ B)
    (hi : a.hom ≫ i = D.f ≫ m.hom) (hp : m.hom ≫ p = D.g ≫ b.hom) :
    ∃ w : i ≫ p = 0, (ShortComplex.mk i p w).ShortExact := by
  have w : i ≫ p = 0 := by
    apply (cancel_epi a.hom).mp
    rw [← Category.assoc,hi,Category.assoc,hp,D.zero_assoc,Limits.comp_zero,Limits.zero_comp]
  exact ⟨w,ShortComplex.shortExact_of_iso (ShortComplex.isoMk a m b hi hp) s⟩

variable (K : Type u) [Field K] [Y.Over (Spec (.of K))] (H : Y.IdealSheafData)

def Equation (j : X ⟶ Y)
    (c : (pullback j).obj H.sheaf ⟶ (pullback j).obj (Y.relativeDifferentials K)) : Prop :=
  ∀ (U : Y.Opens) (s : Γ(H.sheaf,U)),
    c.app (j ⁻¹ᵁ U) (j.pullbackSections H.sheaf U s) =
      j.pullbackSections (Y.relativeDifferentials K) U
        ((Y.universalDerivation K).d (H.sheafι.app U s))

theorem agree (v : X ⟶ H.subscheme)
    (c : (pullback (v ≫ H.subschemeι)).obj H.sheaf ⟶
      (pullback (v ≫ H.subschemeι)).obj (Y.relativeDifferentials K))
    (hc : Equation K H (v ≫ H.subschemeι) c) :
    (pullbackComp v H.subschemeι).hom.app H.sheaf ≫ c =
      (pullback v).map (H.conormalMap K) ≫
        (pullbackComp v H.subschemeι).hom.app (Y.relativeDifferentials K) := by
  apply iter_ext v H.subschemeι H.sheaf
  intro U s
  rw [Hom.comp_app, ConcreteCategory.comp_apply, Hom.comp_app, ConcreteCategory.comp_apply,
    v.pullbackSections_naturality,H.conormalMap_app_pullbackSections]
  exact ((congrArg (c.app ((v ≫ H.subschemeι) ⁻¹ᵁ U)).hom (iter_hom v H.subschemeι _ U s)).trans
    (hc U s)).trans (iter_hom v H.subschemeι _ U _).symm
end

section
/-! Paper I, Proposition 2.6. Short conormal row with the actual differentials for any closed smooth central scheme. -/
variable (K : Type u) [Field K] [Y.Over (Spec (.of K))] [X.Over (Spec (.of K))]

theorem short_over_image (H : Y.IdealSheafData) (v : X ⟶ H.subscheme)
    [v.IsOver (Spec (.of K))] [IsIso v] [Smooth (X ↘ Spec (.of K))]
    (j : X ⟶ Y) [j.IsOver (Spec (.of K))] (hv : v ≫ H.subschemeι = j)
    (c : (pullback j).obj H.sheaf ⟶ (pullback j).obj (Y.relativeDifferentials K))
    (hc : Equation K H j c) :
    ∃ w : c ≫ cotangentMap K j = 0, (ShortComplex.mk c (cotangentMap K j) w).ShortExact := by
  subst j
  have hs : Smooth (H.subscheme ↘ Spec (.of K)) := by
    rw [← HomIsOver.comp_over (f:=inv v) (S:=Spec (.of K))]
    infer_instance
  have s := (H.shortExact_conormalSequence K).map_of_exact (pullback v)
  refine transfer _ s ((pullbackComp v H.subschemeι).app H.sheaf)
    ((pullbackComp v H.subschemeι).app (Y.relativeDifferentials K)) (asIso (cotangentMap K v))
    c _ (agree K H v c hc) ?_
  change (pullbackComp v H.subschemeι).hom.app (Y.relativeDifferentials K) ≫
    cotangentMap K (v ≫ H.subschemeι) =
    (pullback v).map (cotangentMap K H.subschemeι) ≫ cotangentMap K v
  rw [cotangentMap_comp, Iso.hom_inv_id_app_assoc]

variable (j : X ⟶ Y) [j.IsOver (Spec (.of K))] [IsClosedImmersion j]
  [Smooth (X ↘ Spec (.of K))]

theorem central_short :
    ∃ c : (pullback j).obj j.ker.sheaf ⟶ (pullback j).obj (Y.relativeDifferentials K),
      Equation K j.ker j c ∧
      ∃ w : c ≫ cotangentMap K j = 0, (ShortComplex.mk c (cotangentMap K j) w).ShortExact := by
  have hov : j.toImage.IsOver (Spec (.of K)) := by
    constructor
    change j.toImage ≫ j.imageι ≫ Y ↘ Spec (.of K) = X ↘ Spec (.of K)
    rw [← Category.assoc, j.toImage_imageι, HomIsOver.comp_over]
  obtain ⟨c,hc⟩ := differential_along K j.ker j j.toImage j.toImage_imageι
  exact ⟨c,hc,short_over_image K j.ker j.toImage j j.toImage_imageι c hc⟩
end

end
end EPI.Incidence.NormalDirections.Nested
