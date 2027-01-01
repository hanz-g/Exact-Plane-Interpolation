import EPIPaperISexticOriginalCobleWBinaryFormInjective
import EPIPaperISexticOriginalCobleWBinaryFormLinear
import EPIPaperICobleWeightedPolynomialSubspace

/-! The original reciprocal (13.5) inverse, when its actual
polynomial existence and opposite weight are established, is
K-linear and injective on the exact old weighted polynomial space.
The selected inverse polynomial is unique, so no arbitrary nonlinear
choice, alternative root list or field can affect the rank. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj EPI.CobleOppositeRuling
open EPI.CobleWeightedPolynomialSubspace EPI.ProductTwistCoefficientBox
open EPIPaperI.CobleWBranchSeries
open scoped Polynomial
set_option autoImplicit false
universe u w
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev a := originalCobleEulerAllBranchParameter K
abbrev OriginalCobleOldWeightedPolynomialSpace (h q t : ℕ) :=
  weightedPolynomialSubspace K (a K) h q t
abbrev OriginalCobleOppositeWeightedPolynomialSpace (h p : ℕ) (u₀ : ℤ) :=
  weightedPolynomialSubspace K (fun i : ActualE0BranchIndex => -a K i) h p u₀.toNat
private abbrev F (h q : ℕ) (p : WChartRing K) := originalCobleWPolynomialBinaryForm K p h q
private abbrev T (h : ℕ) (u₀ : ℤ) := originalCobleOppositeFractionTransform K h u₀

omit [CharZero K] [IsAlgClosed K] in
private theorem weightedForm_injective {I : Type w} (b : I → K) (h q t : ℕ) :
    Function.Injective (fun p : weightedPolynomialSubspace K b h q t => F K h q p.val) := by
  intro p r he
  have hp : p.val ∈ coefficientBox K h q := p.property.1
  have hr : r.val ∈ coefficientBox K h q := r.property.1
  have hh := original_Coble_W_binary_form_injective_on_coefficientBox K h q
    (show F K h q (⟨p.val,hp⟩ : coefficientBox K h q).val =
      F K h q (⟨r.val,hr⟩ : coefficientBox K h q).val from he)
  exact Subtype.ext (congrArg (fun x : coefficientBox K h q => x.val) hh)

def originalCobleActualOppositeInversePolynomialLinearMap
    (h q p t : ℕ) (u₀ : ℤ)
    (hex : ∀ f : OriginalCobleOldWeightedPolynomialSpace K h q t,
      ∃ g : OriginalCobleOppositeWeightedPolynomialSpace K h p u₀,
        F K h p g.val = (T K h u₀).symm (F K h q f.val)) :
    OriginalCobleOldWeightedPolynomialSpace K h q t →ₗ[K]
      OriginalCobleOppositeWeightedPolynomialSpace K h p u₀ := by
  classical
  let g := fun f => (hex f).choose
  have hg (f : OriginalCobleOldWeightedPolynomialSpace K h q t) :
      F K h p (g f).val = (T K h u₀).symm (F K h q f.val) := (hex f).choose_spec
  refine { toFun := g, map_add' := ?_, map_smul' := ?_ }
  · intro f r
    apply weightedForm_injective K (I := ActualE0BranchIndex) (fun i => -a K i) h p u₀.toNat
    change F K h p (g (f+r)).val = F K h p ((g f).val+(g r).val)
    calc
      _ = (T K h u₀).symm (F K h q (f.val+r.val)) := hg (f+r)
      _ = (T K h u₀).symm (F K h q f.val+F K h q r.val) :=
        congrArg (T K h u₀).symm (original_Coble_W_binary_form_add K h q f.val r.val)
      _ = (T K h u₀).symm (F K h q f.val)+(T K h u₀).symm (F K h q r.val) := map_add _ _ _
      _ = F K h p (g f).val+F K h p (g r).val :=
        congrArg₂ (·+·) (hg f).symm (hg r).symm
      _ = _ := (original_Coble_W_binary_form_add K h p (g f).val (g r).val).symm
  · intro c f
    change g (c • f) = c • g f
    apply weightedForm_injective K (I := ActualE0BranchIndex) (fun i => -a K i) h p u₀.toNat
    change F K h p (g (c • f)).val = F K h p (c • (g f).val)
    calc
      _ = (T K h u₀).symm (F K h q (c • f.val)) := hg (c • f)
      _ = (T K h u₀).symm ((algebraMap K (RatFunc K) c) • F K h q f.val) :=
        congrArg (T K h u₀).symm (original_Coble_W_binary_form_smul_from_K K h q c f.val)
      _ = (algebraMap K (RatFunc K) c) • (T K h u₀).symm (F K h q f.val) := map_smul _ _ _
      _ = (algebraMap K (RatFunc K) c) • F K h p (g f).val :=
        congrArg ((algebraMap K (RatFunc K) c) • ·) (hg f).symm
      _ = _ := (original_Coble_W_binary_form_smul_from_K K h p c (g f).val).symm

theorem original_Coble_actual_opposite_inverse_polynomial_linear_readback
    (h q p t : ℕ) (u₀ : ℤ)
    (hex : ∀ f : OriginalCobleOldWeightedPolynomialSpace K h q t,
      ∃ g : OriginalCobleOppositeWeightedPolynomialSpace K h p u₀,
        F K h p g.val = (T K h u₀).symm (F K h q f.val))
    (f : OriginalCobleOldWeightedPolynomialSpace K h q t) :
    F K h p (originalCobleActualOppositeInversePolynomialLinearMap K h q p t u₀ hex f).val =
      (T K h u₀).symm (F K h q f.val) := (hex f).choose_spec

theorem original_Coble_actual_opposite_inverse_polynomial_linear_injective
    (h q p t : ℕ) (u₀ : ℤ)
    (hex : ∀ f : OriginalCobleOldWeightedPolynomialSpace K h q t,
      ∃ g : OriginalCobleOppositeWeightedPolynomialSpace K h p u₀,
        F K h p g.val = (T K h u₀).symm (F K h q f.val)) :
    Function.Injective (originalCobleActualOppositeInversePolynomialLinearMap K h q p t u₀ hex) := by
  intro f r he
  apply weightedForm_injective K (I := ActualE0BranchIndex) (a K) h q t
  apply (T K h u₀).symm.injective
  have hn := congrArg (fun x : OriginalCobleOppositeWeightedPolynomialSpace K h p u₀ => F K h p x.val) he
  exact (original_Coble_actual_opposite_inverse_polynomial_linear_readback K h q p t u₀ hex f).symm.trans
    (hn.trans (original_Coble_actual_opposite_inverse_polynomial_linear_readback K h q p t u₀ hex r))

end EPIPaperISexticProj.E0AlgebraicSpecialization
