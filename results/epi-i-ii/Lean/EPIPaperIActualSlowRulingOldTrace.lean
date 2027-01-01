import EPIPaperIRulingFibres
import EPIPaperIRulingLocalTest
import EPIPaperIRulingAtPeak
import EPIPaperIIntersectionImage

/-! On the actual slow ruling of the semistable two-gon, the inverse
image of the old component is precisely the same marked pair on Gamma
as the seam trace of the slow curve. Use the actual two closed maps over
their common monomorphic marked base, rather than counting supports. -/
namespace EPI.Incidence.Coble.RulingPoint
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.ActualSecondGeometry
open EPI.Incidence.Coble.FiberEquation
open EPI.Incidence.Coble.ModifiedCentre (Old seam gentleStrict)
open EPI.Incidence.Coble.SpecialUnion (oldIdeal gentleBridge)
universe u

private theorem same_mono_base_trace_le {Z X B : Scheme.{u}}
    (a b : Z ⟶ X) [IsClosedImmersion b] (p : X ⟶ B)
    (c : Z ⟶ B) [Mono c] (ha : a ≫ p = c) (hb : b ≫ p = c) :
    a.ker.comap b ≤ b.ker.comap a := by
  apply order_of_local
  intro R _ _ z h
  have hd : b.ker ≤ (z ≫ a).ker := by
    rw [← map_ker,le_map_iff_comap_le]
    exact h
  let l := IsClosedImmersion.lift b (z ≫ a) hd
  have hl : l ≫ b = z ≫ a := IsClosedImmersion.lift_fac _ _ _
  have hlz : l = z := by
    apply (cancel_mono c).mp
    calc
      l ≫ c = (l ≫ b) ≫ p := by rw [Category.assoc,hb]
      _ = (z ≫ a) ≫ p := congrArg (fun q => q ≫ p) hl
      _ = z ≫ c := by rw [Category.assoc,ha]
  have he : z ≫ b = z ≫ a :=
    (congrArg (fun q => q ≫ b) hlz.symm).trans hl
  rw [← le_map_iff_comap_le,map_ker,he]
  exact Scheme.Hom.le_ker_comp z a

variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {V : Cover T s} {W : Ten → Fin 2 → PowerSeries K}
variable {t : central e ⟶ Surface W}
variable {a : FiberEquation.Complete V W}
variable {h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t}
variable {ψ : Fin 11 → ((FiberEquation.center V).subscheme ⟶ AlphaActualSecond V t)}
variable {θ : (FiberEquation.center V).subscheme ⟶ AlphaActualSecond V t}

theorem actual_slow_ruling_old_trace_eq
    (o : Old a h) (g : Diagram a h ψ θ) :
    (oldIdeal a h).comap θ = (gentleStrict V t).comap (seam a h) ∧
    (oldIdeal a h).comap θ =
      (ExceptionalWeight.point (specialList e) 0).comap (FiberEquation.center V).subschemeι := by
  let r := seam a h
  let p := alphaActualSecondProjection V t
  let c := centerIn V t
  let O := oldIdeal a h
  let E := alphaActualSecondExceptionalIdeal V t
  let D := gentleStrict V t
  let _ : IsClosedImmersion r := SpecialUnion.seam_closed a h
  let _ : IsClosedImmersion θ := g.gentle.1
  let _ : IsClosedImmersion c := alpha_actual_second_center_closed (V:=V) h
  have hS : r.ker = O ⊔ E := by
    have z := SpecialUnion.overlap a h (⊥ : (AlphaActualSecond V t).IdealSheafData)
    simpa only [comap_bot,Scheme.IdealSheafData.map_bot,bot_sup_eq] using z
  have hθ : θ.ker = D ⊔ E := g.gentle.2.2.symm
  have hr : r ≫ p = c := seam_above a h
  have ht : θ ≫ p = c := g.gentle.2.1
  have he : r.ker.comap θ = θ.ker.comap r := le_antisymm
    (same_mono_base_trace_le r θ p c hr ht)
    (same_mono_base_trace_le θ r p c ht hr)
  have hEθ : E.comap θ = ⊥ :=
    (le_ker_iff_comap_eq_bot _ _).mp (le_sup_right.trans hθ.ge)
  have hEr : E.comap r = ⊥ :=
    (le_ker_iff_comap_eq_bot _ _).mp (le_sup_right.trans hS.ge)
  rw [hS,hθ,comap_sup,comap_sup,hEθ,hEr,sup_bot_eq,sup_bot_eq] at he
  exact ⟨he,he.trans o.seam_ideals.2⟩

end
end EPI.Incidence.Coble.RulingPoint
