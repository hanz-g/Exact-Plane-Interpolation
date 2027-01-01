import EPINativeCurveResidueWedge
import EPIExtensionRow
import TauCeti.AlgebraicGeometry.VectorBundle.ShortExact
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
import TauCeti.AlgebraicGeometry.IdealSheaf.Section
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-! Actual selected first spatial ideal on a smooth curve: the original
unit-to-line extension twisted by the actual point ideal is rank two.
An independent pair of first-order values on the reduced marked
subscheme has nonzero wedge at the *same* canonical residue point.
The scalar ring of the reduced subscheme and the factorization of its
closed immersion are proved, not replaced by arbitrary fibre data. -/
namespace EPI.NativeFirstIdealResidueWedge
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace
open Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
universe u

/-- Rigid scalar lemma used only inside the actual reduced-mark calculation. -/
private theorem independentExteriorPair
    (K : Type u) [Field K] {E : Type u} [AddCommGroup E] [Module K E]
    (r : Fin 2 → E) (h : LinearIndependent K r) :
    exteriorPower.ιMulti K 2 r ≠ 0 := by
  let u : Set.powersetCard (Fin 2) 2 := Set.powersetCard.ofFinEmbEquiv (OrderEmbedding.id (Fin 2))
  have hn := (exteriorPower.ιMulti_family_linearIndependent_field (n := 2) h).ne_zero u
  simpa only [exteriorPower.ιMulti_family, u, Equiv.symm_apply_apply,
    OrderEmbedding.coe_id, Function.comp_id] using hn

/-- The affine exterior calculation has rigid scheme/module carriers.
Its scalar map is the actual structure map to the ground field. -/
private theorem affineWedgeFromBaseIndependent
    (k : Type u) [Field k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
    [IsAffine Y] (N : Y.Modules) [N.IsQuasicoherent]
    (ha : Function.Bijective (baseRingToGlobalSections k Y))
    (r : Fin 2 → Γ(N,⊤))
    (hm : let _ : Module k Γ(N,⊤) := Scheme.Modules.globalSectionsBaseModule k Y N;
      LinearIndependent k r) :
    N.exteriorPowerMk (R := Y.sheaf) (op (⊤ : Y.Opens)) r ≠ 0 := by
  let : Module k Γ(N,⊤) := Scheme.Modules.globalSectionsBaseModule k Y N
  let a : k →+* Γ(Y,⊤) := baseRingToGlobalSections k Y
  let e := RingEquiv.ofBijective a ha
  let : Field Γ(Y,⊤) := (e.symm.toMulEquiv.isField (Field.toIsField k)).toField
  have hLI : LinearIndependent Γ(Y,⊤) r := by
    have hp := linearIndependent_fin2.mp hm
    refine linearIndependent_fin2.mpr ⟨hp.1,?_⟩
    intro c hc
    obtain ⟨b,hb⟩ := ha.surjective c
    exact hp.2 b ((Scheme.Modules.base_smul_globalSections k Y N b (r 1)).trans
      ((congrArg (fun z : Γ(Y,⊤) => z • r 1) hb).trans hc))
  have hExt : exteriorPower.ιMulti Γ(Y,⊤) 2 r ≠ 0 :=
    independentExteriorPair Γ(Y,⊤) r hLI
  let eW := N.exteriorPowerSectionsEquiv (isAffineOpen_top Y) 2
  intro hz
  apply hExt
  apply eW.injective
  have hRead : eW (exteriorPower.ιMulti Γ(Y,⊤) 2 r) =
      N.exteriorPowerMk (R := Y.sheaf) (op (⊤ : Y.Opens)) r :=
    (N.exteriorPowerSectionsEquiv_apply (isAffineOpen_top Y) 2 _).trans
      (N.exteriorPowerSections_mk ⊤ r)
  exact hRead.trans (hz.trans (map_zero eW).symm)

/-- Canonical comparison of the actual section pullbacks along a factorization.
The rigid coefficient module and arrows avoid reduction of the original
marked extension telescope in the two injectivity tests. -/
private theorem nonzeroOfResidueFactor
    {X Y Z : Scheme.{u}} (A : X.Modules) (j : Y ⟶ X) (f : Z ⟶ X)
    (g : Y ⟶ Z) (hg : g ≫ f = j) (v : Γ(A,⊤))
    (hjNZ : j.pullbackSectionsLE A ⊤ ⊤ j.preimage_top.ge v ≠ 0) :
    f.pullbackSectionsLE A ⊤ ⊤ f.preimage_top.ge v ≠ 0 := by
  intro hfZ
  let p₁ := (Scheme.Modules.pullbackCongr hg).inv.app A
  let p₂ := (Scheme.Modules.pullbackComp g f).inv.app A
  let : IsIso p₁ := inferInstanceAs (IsIso ((Scheme.Modules.pullbackCongr hg).inv.app A))
  let : IsIso p₂ := inferInstanceAs (IsIso ((Scheme.Modules.pullbackComp g f).inv.app A))
  have hfZ' : f.pullbackSections A ⊤ v = 0 :=
    (f.pullbackSectionsLE_top A v).symm.trans hfZ
  have hComp : Scheme.Modules.Hom.app (X := Y) p₂ ⊤
      (Scheme.Modules.Hom.app (X := Y) p₁ ⊤ (j.pullbackSections A ⊤ v)) =
      g.pullbackSections ((Scheme.Modules.pullback f).obj A) ⊤ (f.pullbackSections A ⊤ v) :=
    f.pullbackSections_comp_of_eq A g hg v
  have hgZ : g.pullbackSections ((Scheme.Modules.pullback f).obj A) ⊤
      (f.pullbackSections A ⊤ v) = 0 :=
    (congrArg (g.pullbackSections ((Scheme.Modules.pullback f).obj A) ⊤) hfZ').trans
      (map_zero (g.pullbackSections ((Scheme.Modules.pullback f).obj A) ⊤))
  have hp₁0 : Scheme.Modules.Hom.app (X := Y) p₁ ⊤ 0 = 0 :=
    map_zero (ConcreteCategory.hom (Scheme.Modules.Hom.app (X := Y) p₁ ⊤))
  have hp₂0 : Scheme.Modules.Hom.app (X := Y) p₂ ⊤ 0 = 0 :=
    map_zero (ConcreteCategory.hom (Scheme.Modules.Hom.app (X := Y) p₂ ⊤))
  have h00 : Scheme.Modules.Hom.app (X := Y) p₂ ⊤
      (Scheme.Modules.Hom.app (X := Y) p₁ ⊤ 0) = 0 :=
    (congrArg (fun z => Scheme.Modules.Hom.app (X := Y) p₂ ⊤ z) hp₁0).trans hp₂0
  have hp₂Z : Scheme.Modules.Hom.app (X := Y) p₂ ⊤
      (Scheme.Modules.Hom.app (X := Y) p₁ ⊤ (j.pullbackSections A ⊤ v)) =
      Scheme.Modules.Hom.app (X := Y) p₂ ⊤ (Scheme.Modules.Hom.app (X := Y) p₁ ⊤ 0) :=
    (hComp.trans hgZ).trans h00.symm
  have hjZ : j.pullbackSections A ⊤ v = 0 :=
    (ConcreteCategory.bijective_of_isIso (Scheme.Modules.Hom.app (X := Y) p₁ ⊤)).injective
      ((ConcreteCategory.bijective_of_isIso (Scheme.Modules.Hom.app (X := Y) p₂ ⊤)).injective hp₂Z)
  exact hjNZ ((j.pullbackSectionsLE_top A v).trans hjZ)

theorem actual_native_first_ideal_residue_wedge
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
    (M : InvertibleSheaf X)
    (R : EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) M.obj)
    (q : Spec (.of k) ⟶ X) (hq : q ≫ (X ↘ Spec (.of k)) = 𝟙 _) :
    let J := q.ker^1
    let j := J.subschemeι
    let _ : J.subscheme.Over (Spec (.of k)) := ⟨j ≫ (X ↘ Spec (.of k))⟩
    let W : X.Modules := R.E ⊗ J.sheaf
    let N := (Scheme.Modules.pullback j).obj W
    let _ : Module k Γ(N,⊤) := Scheme.Modules.globalSectionsBaseModule k J.subscheme N
    ∀ m : Fin 2 → Γ(W,⊤),
      LinearIndependent k (fun i => j.pullbackSectionsLE W ⊤ ⊤ j.preimage_top.ge (m i)) →
      (∃ V : FiniteLocallyFreeSheaf.FixedRank X 2, V.obj.obj = W) ∧
      let x := q (IsLocalRing.closedPoint k)
      let f := X.fromSpecResidueField x
      ((Scheme.Modules.pullback f).obj W).exteriorPowerMk
        (R := (Spec (X.residueField x)).sheaf)
        (op (⊤ : (Spec (X.residueField x)).Opens))
        (fun i => f.pullbackSectionsLE W ⊤ ⊤ f.preimage_top.ge (m i)) ≠ 0 := by
  let f₀ := X ↘ Spec (.of k)
  let : IsSeparated f₀ := inferInstanceAs (IsSeparated (X ↘ Spec (.of k)))
  let : IsClosedImmersion q := q.isClosedImmersion_of_comp_eq_id hq
  let J := q.ker^1
  let Y := J.subscheme
  let j : Y ⟶ X := J.subschemeι
  let : Y.Over (Spec (.of k)) := ⟨j ≫ f₀⟩
  let W : X.Modules := R.E ⊗ J.sheaf
  let N : Y.Modules := (Scheme.Modules.pullback j).obj W
  let : Module k Γ(N,⊤) := Scheme.Modules.globalSectionsBaseModule k Y N
  let x := q (IsLocalRing.closedPoint k)
  let Z := Spec (X.residueField x)
  let f : Z ⟶ X := X.fromSpecResidueField x
  change ∀ m : Fin 2 → Γ(W,⊤),
      LinearIndependent k (fun i => j.pullbackSectionsLE W ⊤ ⊤ j.preimage_top.ge (m i)) →
      (∃ V : FiniteLocallyFreeSheaf.FixedRank X 2, V.obj.obj = W) ∧
      ((Scheme.Modules.pullback f).obj W).exteriorPowerMk (R := Z.sheaf)
        (op (⊤ : Z.Opens))
        (fun i => f.pullbackSectionsLE W ⊤ ⊤ f.preimage_top.ge (m i)) ≠ 0
  intro m hm
  have hI : q.ker.IsEffectiveCartier :=
    (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension
      (s := q) (f := f₀) (hs := hq)).isEffectiveCartier
  have hJ : J.IsEffectiveCartier := TauCeti.isEffectiveCartier_pow hI 1
  let U : InvertibleSheaf X := ⟨SheafOfModules.unit X.ringCatSheaf, inferInstance⟩
  let U₁ := (InvertibleSheaf.toFixedRankOne X).obj U
  let M₁ := (InvertibleSheaf.toFixedRankOne X).obj M
  let V₀ : FiniteLocallyFreeSheaf.FixedRank X 2 :=
    FiniteLocallyFreeSheaf.FixedRank.ofShortExact (E := U₁) (G := M₁) R.short
  have hV₀ : V₀.obj.obj = R.E :=
    FiniteLocallyFreeSheaf.FixedRank.ofShortExact_obj_obj (E := U₁) (G := M₁) R.short
  let V := V₀.twist hJ.toInvertibleSheaf
  have hV : V.obj.obj = W :=
    (FiniteLocallyFreeSheaf.FixedRank.twist_obj_obj V₀ hJ.toInvertibleSheaf).trans
      (congrArg (fun a : X.Modules => a ⊗ J.sheaf) hV₀)
  refine ⟨⟨V,hV⟩,?_⟩
  have hW : Scheme.Modules.isFiniteLocallyFree X W := hV ▸ V.obj.property
  let : W.IsQuasicoherent := Scheme.Modules.isQuasicoherent_of_isFiniteLocallyFree W hW
  let : N.IsQuasicoherent := Scheme.Modules.isQuasicoherent_pullback j W
  have hGround (I : X.IdealSheafData) (hI' : I = q.ker) :
      IsIso (I.subschemeι ≫ f₀) := by
    subst I
    exact q.isIso_ker_subschemeι_comp hq
  let : IsIso (j ≫ f₀) := hGround J (pow_one _)
  let : IsAffine Y := IsAffine.of_isIso (j ≫ f₀)
  let : IsIso (j ≫ f₀).appTop := Scheme.Γ.map_isIso (j ≫ f₀).op
  have ha : Function.Bijective (baseRingToGlobalSections k Y) := by
    change Function.Bijective (((Scheme.ΓSpecIso (.of k)).inv ≫ (j ≫ f₀).appTop).hom)
    exact ConcreteCategory.bijective_of_isIso ((Scheme.ΓSpecIso (.of k)).inv ≫ (j ≫ f₀).appTop)
  let r : Fin 2 → Γ(N,⊤) := fun i => j.pullbackSectionsLE W ⊤ ⊤ j.preimage_top.ge (m i)
  have hWedge : N.exteriorPowerMk (R := Y.sheaf) (op (⊤ : Y.Opens)) r ≠ 0 :=
    affineWedgeFromBaseIndependent k N ha r hm
  let A : X.Modules := (SheafOfModules.exteriorPower X.sheaf 2).obj W
  let v : Γ(A,⊤) := W.exteriorPowerMk (R := X.sheaf) (op (⊤ : X.Opens)) m
  let Cj := (Scheme.Modules.pullbackExteriorPowerComparison j 2).app W
  have hjRead : Scheme.Modules.Hom.app (X := Y) Cj ⊤
      (j.pullbackSectionsLE A ⊤ ⊤ j.preimage_top.ge v) =
      N.exteriorPowerMk (R := Y.sheaf) (op (⊤ : Y.Opens)) r :=
    EPI.NativeCurveResidueWedge.actual_native_global_wedge_pullback j W 2 m
  have hjNZ : j.pullbackSectionsLE A ⊤ ⊤ j.preimage_top.ge v ≠ 0 := by
    intro hz
    exact hWedge (hjRead.symm.trans
      ((congrArg (fun t => Scheme.Modules.Hom.app (X := Y) Cj ⊤ t) hz).trans
        (map_zero (ConcreteCategory.hom (Scheme.Modules.Hom.app (X := Y) Cj ⊤)))))
  let F := (Scheme.Modules.pullback f).obj W
  let Cf := (Scheme.Modules.pullbackExteriorPowerComparison f 2).app W
  let : IsIso Cf := inferInstanceAs (IsIso ((Scheme.Modules.pullbackExteriorPowerComparison f 2).app W))
  have hfRead : Scheme.Modules.Hom.app (X := Z) Cf ⊤
      (f.pullbackSectionsLE A ⊤ ⊤ f.preimage_top.ge v) =
      F.exteriorPowerMk (R := Z.sheaf) (op (⊤ : Z.Opens))
        (fun i => f.pullbackSectionsLE W ⊤ ⊤ f.preimage_top.ge (m i)) :=
    EPI.NativeCurveResidueWedge.actual_native_global_wedge_pullback f W 2 m
  intro hzero
  have hfZ : f.pullbackSectionsLE A ⊤ ⊤ f.preimage_top.ge v = 0 := by
    apply (ConcreteCategory.bijective_of_isIso (Scheme.Modules.Hom.app (X := Z) Cf ⊤)).injective
    exact hfRead.trans (hzero.trans
      (map_zero (ConcreteCategory.hom (Scheme.Modules.Hom.app (X := Z) Cf ⊤))).symm)
  let hle : q.ker ≤ J := (show J = q.ker from pow_one _).ge
  let c : Y ⟶ q.ker.subscheme := Scheme.IdealSheafData.inclusion hle
  let b : Spec (.of k) ⟶ Z := Spec.map (X.descResidueField (Scheme.stalkClosedPointTo q))
  have hb : b ≫ f = q :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField k X q
  have hqfac : inv q.toImage ≫ q = q.ker.subschemeι := by
    exact (IsIso.inv_comp_eq q.toImage).mpr q.toImage_imageι.symm
  let g : Y ⟶ Z := c ≫ inv q.toImage ≫ b
  have hg : g ≫ f = j := by
    calc
      g ≫ f = c ≫ inv q.toImage ≫ q := by simp only [g,Category.assoc,hb]
      _ = c ≫ q.ker.subschemeι := congrArg (fun z : q.ker.subscheme ⟶ X => c ≫ z) hqfac
      _ = j := inclusion_subschemeι hle
  exact (nonzeroOfResidueFactor A j f g hg v hjNZ) hfZ

end
end EPI.NativeFirstIdealResidueWedge
