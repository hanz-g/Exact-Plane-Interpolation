import BiranIIEtalePoint
import BiranIITwoCoordinates
import BiranIIGridExtension
import BiranIIFatPoints
import Mathlib.Algebra.MvPolynomial.Funext

/-! A chart of the actual affine plane, sending the coordinate functions to
the original variables. This discharges the étale and tangent hypotheses,
and identifies every fat-point submodule with the kernel of atSites. -/
namespace EPI.Plane
open BiranII LinearMap MvPolynomial
noncomputable section
set_option autoImplicit false
variable (K : Type*) [Field K]

def axes : Bool → planeRing K := fun b => if b then xMinus 0 else yMinus 0

theorem axes_eval (z : Bool → K) :
    (affineEvaluation (z true,z false)).comp (aeval (R := K) (axes K)) = aeval z := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply,aeval_X,aeval_X]
  cases i <;> exact sub_zero _

theorem onto : Function.Surjective (aeval (R := K) (axes K)) := by
  have h : Algebra.adjoin K ({xMinus (0 : K), yMinus (0 : K)} : Set (planeRing K)) ≤
      (aeval (R := K) (axes K)).range := by
    apply Algebra.adjoin_le
    intro f hf
    rcases Set.mem_insert_iff.mp hf with h | h
    · exact ⟨X true,(aeval_X (R := K) (axes K) true).trans h.symm⟩
    · exact ⟨X false,(aeval_X (R := K) (axes K) false).trans (Set.mem_singleton_iff.mp h).symm⟩
  exact fun f => h (two_coordinates f)

variable [Infinite K]

theorem bijective : Function.Bijective (aeval (R := K) (axes K)) := by
  refine ⟨fun P Q h => ?_,onto K⟩
  apply MvPolynomial.funext
  intro z
  rw [← aeval_eq_eval,← axes_eval K z,AlgHom.comp_apply,AlgHom.comp_apply,h]

def coordinates : MvPolynomial Bool K ≃ₐ[K] planeRing K :=
  AlgEquiv.ofBijective _ (bijective K)

theorem coordinates_X (i : Bool) : coordinates K (X i) = axes K i := aeval_X _ _

omit [Infinite K] in
theorem hom_ext {B : Type*} [CommRing B] [Algebra K B] {f g : planeRing K →ₐ[K] B}
    (hx : f (xMinus 0) = g (xMinus 0)) (hy : f (yMinus 0) = g (yMinus 0)) : f = g := by
  have h : f.comp (aeval (R := K) (axes K)) = g.comp (aeval (R := K) (axes K)) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,AlgHom.comp_apply,aeval_X]
    cases i
    · exact hy
    · exact hx
  apply AlgHom.ext
  intro a
  obtain ⟨b,rfl⟩ := onto K a
  exact DFunLike.congr_fun h b

theorem axes_etale : etaleCoordinates K (xMinus (0 : K)) (yMinus 0) := by
  intro B C _ _ _ _ π _ _ p b c hb hc
  let q := aeval (R := K) (fun i : Bool => if i then b else c)
  let f := q.comp (coordinates K).symm.toAlgHom
  have e (i : Bool) : f (axes K i) = if i then b else c := by
    change q ((coordinates K).symm _) = _
    rw [← coordinates_X,AlgEquiv.symm_apply_apply]
    exact aeval_X _ _
  have hx : f (xMinus 0) = b := e true
  have hy : f (yMinus 0) = c := e false
  have h : π.comp f = p := hom_ext K (by rw [AlgHom.comp_apply,hx,hb])
    (by rw [AlgHom.comp_apply,hy,hc])
  refine ⟨f,⟨fun a => DFunLike.congr_fun h a,hx,hy⟩,?_⟩
  exact fun g hg => hom_ext K (hg.2.1.trans hx.symm) (hg.2.2.trans hy.symm)

omit [Infinite K] in
theorem separate (a : planeRing K) (h : ∀ z, affineEvaluation z a = 0) : a = 0 :=
  Subtype.ext (funext h)

def chart : LocalCoordinates K (planeRing K) := (chart_of_etale (axes_etale K)).choose

def frame : Frame K (planeRing K) := toFrame (chart K) affineEvaluation (separate K)

theorem span (z : K × K) : cotangentSpan (frame K) (affineEvaluation z) :=
  local_span _ _ _ _

theorem frame_axes : (frame K).x = xMinus 0 ∧ (frame K).y = yMinus 0 :=
  (chart_of_etale (axes_etale K)).choose_spec

def sections (d : ℕ) : Lower K d →ₗ[K] planeRing K :=
  (toRing K).comp (affineLift K d)

omit [Infinite K] in
theorem sections_eval {d : ℕ} (c : Lower K d) (z : K × K) :
    affineEvaluation z (sections K d c) = planeValue c z := rfl

variable {K}

theorem sections_injective (d : ℕ) : Function.Injective (sections K d) := by
  intro a b e
  exact values_injective K d (congrArg Subtype.val e)

theorem fat_eq {ι : Type*} (n : ι → ℕ) (u : ι → K × K) (d : ℕ) :
    fatAtMany affineEvaluation (sections K d) n u = ker (atSites n u d) := by
  ext c
  rw [mem_fatAtMany,mem_ker,site_zero_iff]
  exact forall_congr' fun i => plane_ideal_iff (u i) _ (n i)

theorem jets_eq [CharZero K] {ι : Type*} (n : ι → ℕ) (u : ι → K × K) (d : ℕ) :
    ker (chartJets (frame K) affineEvaluation (sections K d) n u) = ker (atSites n u d) := by
  rw [chart_ker_is_fat _ _ _ (fun z => cotangent_euler _ _ (span K z)),fat_eq]

end
end EPI.Plane
