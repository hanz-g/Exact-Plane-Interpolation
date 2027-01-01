import EPIPaperICobleSecondNativeReesChartRestriction
import EPIPaperICobleSecondNativeExceptionalFibre

/-! The native restriction of two degree-one charts of the original Rees
maps the actual exceptional ideal onto the smaller actual exceptional
ideal.  Its quotient carries the homogeneous ratio and the actual
projection to the native exceptional fibre, without changing the centre. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart
open AlgebraicGeometry CategoryTheory HomogeneousLocalization BiranII
open scoped AlgebraicGeometry
universe u
variable {A B : Type u} [CommRing A] [CommRing B]
variable (f : A →+* B) (I : Ideal A) (J : Ideal B) (hI : I.map f≤J)
variable (t : actualReesIndex I) (s : actualReesIndex J)
private abbrev φ (ht : f t.val=s.val) : actualReesChart I t →+* actualReesChart J s :=
  nativeReesChartRestriction f I J hI t s ht
private abbrev qI := nativeExceptionalChartQuotient I t
private abbrev qJ := nativeExceptionalChartQuotient J s

theorem nativeExceptionalChartRestriction_ideal (ht : f t.val=s.val) :
    (nativeExceptionalIdeal I t).map (φ f I J hI t s ht)=nativeExceptionalIdeal J s := by
  let h : φ f I J hI t s ht (algebraMap A (actualReesChart I t) t.val) =
      algebraMap B (actualReesChart J s) s.val :=
    (nativeReesChartRestriction_coeff f I J hI t s ht t.val).trans
      (congrArg (algebraMap B (actualReesChart J s)) ht)
  change (Ideal.span (Set.singleton (algebraMap A (actualReesChart I t) t.val))).map
      (φ f I J hI t s ht) =
    Ideal.span (Set.singleton (algebraMap B (actualReesChart J s) s.val))
  rw [Ideal.map_span]
  exact congrArg Ideal.span (Set.image_singleton.trans (congrArg Set.singleton h))

def nativeExceptionalChartRestriction (ht : f t.val=s.val) :
    nativeExceptionalChartRing I t →+* nativeExceptionalChartRing J s :=
  Ideal.quotientMap (nativeExceptionalIdeal J s) (φ f I J hI t s ht)
    (Ideal.map_le_iff_le_comap.mp (nativeExceptionalChartRestriction_ideal f I J hI t s ht).le)

theorem nativeExceptionalChartRestriction_mk (ht : f t.val=s.val) (x : actualReesChart I t) :
    nativeExceptionalChartRestriction f I J hI t s ht (qI I t x) =
      qJ J s (φ f I J hI t s ht x) := rfl

theorem nativeExceptionalChartRestriction_ratio (ht : f t.val=s.val)
    (g : actualReesIndex I) (g' : actualReesIndex J) (hg : f g.val=g'.val) :
    nativeExceptionalChartRestriction f I J hI t s ht (qI I t (reesChartRatio I t g)) =
      qJ J s (reesChartRatio J s g') :=
  (nativeExceptionalChartRestriction_mk f I J hI t s ht (reesChartRatio I t g)).trans
    (congrArg (qJ J s) (nativeReesChartRestriction_ratio f I J hI t s ht g g' hg))

theorem nativeExceptionalChartRestriction_coeff (ht : f t.val=s.val) (a : A) :
    nativeExceptionalChartRestriction f I J hI t s ht
      (nativeExceptionalChartBase I t (Ideal.Quotient.mk I a)) =
    nativeExceptionalChartBase J s (Ideal.Quotient.mk J (f a)) :=
  (nativeExceptionalChartRestriction_mk f I J hI t s ht (algebraMap A (actualReesChart I t) a)).trans
    (congrArg (qJ J s) (nativeReesChartRestriction_coeff f I J hI t s ht a))

theorem nativeExceptionalChartRestriction_proj (ht : f t.val=s.val)
    (hR : HomogeneousIdeal.irrelevant (reesAlgebra.grade J) ≤
      (HomogeneousIdeal.irrelevant (reesAlgebra.grade I)).map (nativeReesSectionGradedMap f hI)) :
    Spec.map (CommRingCat.ofHom (nativeExceptionalChartRestriction f I J hI t s ht)) ≫
      nativeExceptionalFibreChart I t ≫ nativeExceptionalFibreToProj I =
    nativeExceptionalFibreChart J s ≫ nativeExceptionalFibreToProj J ≫
      Proj.map (nativeReesSectionGradedMap f hI) hR := by
  let e := CommRingCat.ofHom (nativeExceptionalChartRestriction f I J hI t s ht)
  let k := CommRingCat.ofHom (φ f I J hI t s ht)
  let a := CommRingCat.ofHom (qI I t)
  let b := CommRingCat.ofHom (qJ J s)
  have hq : a ≫ e = k ≫ b := by
    ext x
    exact nativeExceptionalChartRestriction_mk f I J hI t s ht x
  have h := nativeReesChartRestriction_square f I J hI t s ht hR
  calc
    _ = Spec.map e ≫ Spec.map a ≫ ambientNativeChartArrow I t := by
      rw [nativeExceptionalFibreChart_proj]
    _ = Spec.map (a ≫ e) ≫ ambientNativeChartArrow I t :=
      (Spec.map_comp_assoc a e _).symm
    _ = Spec.map (k ≫ b) ≫ ambientNativeChartArrow I t :=
      congrArg (fun z => Spec.map z ≫ ambientNativeChartArrow I t) hq
    _ = Spec.map b ≫ Spec.map k ≫ ambientNativeChartArrow I t :=
      Spec.map_comp_assoc k b _
    _ = Spec.map b ≫ ambientNativeChartArrow J s ≫ Proj.map (nativeReesSectionGradedMap f hI) hR :=
      congrArg (fun z => Spec.map b ≫ z) h.symm
    _ = _ := (Category.assoc _ _ _).symm.trans
      ((congrArg (fun z => z≫Proj.map (nativeReesSectionGradedMap f hI) hR)
        (nativeExceptionalFibreChart_proj J s).symm).trans (Category.assoc _ _ _))

end EPIPaperI.CobleSecondBlowupChart
