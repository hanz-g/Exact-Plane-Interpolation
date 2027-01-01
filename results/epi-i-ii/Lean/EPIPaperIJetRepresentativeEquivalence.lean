import EPIPaperIJetRepresentativeChange

/-! The coefficient spaces are canonically isomorphic under changes
of jet representatives by the jet of a global polynomial. In top
degree the induced map on the plane coefficient is the identity. -/
namespace EPI.Incidence.Coble.TwoWeights
open EPI.Incidence.Coble.Normal FastCurve PowerSeries Module
noncomputable section
set_option autoImplicit false
universe u v w
variable {K : Type u} [Field K]
open Marked hiding X
open BiranII EPIOneMarkedRees EPI.PolynomialJet EPIShared.ActualAtSitesMatrix
open Image Bridge Smoothing Seam MarkedSlice IntegralSpecialization
variable {D : Div} {v : Ten → K × K} {b : Ten → PowerSeries K × PowerSeries K}
variable {x y g : coeffRing K} {q p a c w : ℕ}
variable {f s r : R K}
open EPIPaperI.ActualInitialWeightIdeals


attribute [local instance 2100] Field.toCommRing
open MvPolynomial hiding X C constantCoeff
variable {d n j m : ℕ}

open PlaneBlowup
variable {A : Div}

open EPI.Incidence.Coble.Germ EPI.Incidence.Coble.Cusp

namespace CentralJets
open MarkedCharts
variable (X : Actual v A f) (D : Div) (l : Ten) (i : Fin 2) (z : TestRow A → K)

variable {z z' : TestRow A → K} {h : CoeffCol A → K}

theorem translate_mem (X : Actual v A f) (h : CoeffCol A → K)
    {y : Fin (m+1) → Coord f} (hy : y ∈ space X D s z q p a c m) :
    shift 1 (-res f (Seam.unpack h)) y ∈
      space X D s (z + jetRows A v h) q p a c m := by
  have d : (-(Seam.unpack h)).totalDegree ≤ f.totalDegree := by
    rw [totalDegree_neg]
    have t := Smoothing.unpack_le h
    exact le_trans t (by rw [← X.degree,Int.toNat_natCast])
  rw [space,Submodule.mem_inf,Submodule.mem_inf] at hy ⊢
  rcases hy with ⟨⟨t,u⟩,g⟩
  refine ⟨⟨?_,shift_mem (profile_descends _ _ _ _ _) _ _ u⟩,?_⟩
  · simpa only [map_neg] using translate_bounded d t
  · simp only [charts,Submodule.mem_iInf] at g ⊢
    exact fun l i => local_translation X D l i _ rfl z h (g l i)

def reindex (X : Actual v A f) (D : Div) (s : R K)
    (z : TestRow A → K) (q p a c m : ℕ) (h : CoeffCol A → K) :
    space X D s z q p a c m ≃ₗ[K] space X D s (z + jetRows A v h) q p a c m where
  toFun u := ⟨_,translate_mem D X h u.property⟩
  invFun u := ⟨shift 1 (res f (Seam.unpack h)) u.val, by
    have r := translate_mem D X (-h) u.property
    have t : Seam.unpack (-h) = -Seam.unpack h := by
      simp [Seam.unpack,← Finset.sum_neg_distrib]
    simpa only [map_neg,add_neg_cancel_right,t,neg_neg] using r⟩
  left_inv u := Subtype.ext (by
    change shift 1 (res f (Seam.unpack h)) (shift 1 (-res f (Seam.unpack h)) u.val) = u.val
    rw [shift_comp,one_mul,one_mul,add_neg_cancel,shift_id])
  right_inv u := Subtype.ext (by
    change shift 1 (-res f (Seam.unpack h)) (shift 1 (res f (Seam.unpack h)) u.val) = u.val
    rw [shift_comp,one_mul,one_mul,neg_add_cancel,shift_id])
  map_add' u w := Subtype.ext (by
    exact (shiftMap (AlgHom.id K (Coord f)) 1 (-res f (Seam.unpack h)) m).map_add u.val w.val)
  map_smul' k u := Subtype.ext (by
    exact (shiftMap (AlgHom.id K (Coord f)) 1 (-res f (Seam.unpack h)) m).map_smul k u.val)

theorem reindex_last (h : CoeffCol A → K) (u : space X D s z q p a c m) :
    (reindex X D s z q p a c m h u).val (Fin.last m) = u.val (Fin.last m) := by
  change shift 1 (-res f (Seam.unpack h)) u.val (Fin.last m) = _
  rw [shift_last,one_pow,mul_one]

end CentralJets

end
end EPI.Incidence.Coble.TwoWeights
