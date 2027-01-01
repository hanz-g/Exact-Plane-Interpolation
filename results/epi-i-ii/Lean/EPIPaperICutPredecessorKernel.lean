import EPIPaperICutJointBound

/-! Removing a zero top coefficient preserves the plane bounds,
the crossing orders and all twenty exceptional divisibilities. -/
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

namespace MarkedCharts
variable (M : MarkedCharts v b A x q) (l : Ten) (i : Fin 2)

theorem append_bounded (f : R K) (d t : ℕ) (u : Fin (m+1) → Coord f) :
    appendZero u ∈ boundedFamily f d t (m+1) ↔ u ∈ boundedFamily f d t m := by
  constructor
  · intro h i _
    simpa only [appendZero,Fin.snoc_castSucc,Fin.val_castSucc] using
      h i.castSucc (Set.mem_univ _)
  · intro h i _
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [appendZero]
    · simpa only [appendZero,Fin.snoc_castSucc,Fin.val_castSucc] using h j (Set.mem_univ _)

theorem append_transfer (u : Fin (m+1) → Coord (fibre K x)) :
    M.transfer l i (m+1) (appendZero u) = appendZero (M.transfer l i m u) := by
  have e : M.traceAt l i ∘ appendZero u = appendZero (M.traceAt l i ∘ u) :=
    appendZero_apply (M.traceAt l i).toRingHom u
  simp only [transfer,shiftMap,LinearMap.coe_mk,AddHom.coe_mk,e,shift_append]

theorem append_cut (M : MarkedCharts v b A x q) (u : Fin (m+1) → Coord (fibre K x)) :
    appendZero u ∈ M.cut D y p a c (m+1) ↔ u ∈ M.cut D y p a c m := by
  rw [mem_cut,mem_cut,append_bounded,append_filtered]
  refine and_congr Iff.rfl (forall_congr' fun l => forall_congr' fun i => ?_)
  rw [append_transfer]
  constructor
  · intro h j
    simpa only [appendZero,Fin.snoc_castSucc] using h j.castSucc
  · intro h j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp [appendZero]
    · simpa only [appendZero,Fin.snoc_castSucc] using h k

def raise (M : MarkedCharts v b A x q) (D : Div) (y : coeffRing K) (p a c m : ℕ) :
    M.cut D y p a c m →ₗ[K] M.cut D y p a c (m+1) where
  toFun u := ⟨appendZero u.val,(M.append_cut u.val).mpr u.property⟩
  map_add' _ _ := by
    apply Subtype.ext
    funext i
    refine Fin.lastCases ?_ (fun k => ?_) i <;> simp [appendZero]
  map_smul' _ _ := by
    apply Subtype.ext
    funext i
    refine Fin.lastCases ?_ (fun k => ?_) i <;> simp [appendZero]

def project (M : MarkedCharts v b A x q) (D : Div) (y : coeffRing K) (p a c m : ℕ) :=
  (tailMap (fibre K x) m).domRestrict (M.cut D y p a c m)

theorem ker_project (M : MarkedCharts v b A x q) (D : Div) (y : coeffRing K) (p a c m : ℕ) :
    LinearMap.ker (M.project D y p a c (m+1)) = LinearMap.range (M.raise D y p a c m) := by
  ext u
  rw [LinearMap.mem_ker,LinearMap.mem_range]
  change u.val (Fin.last (m+1)) = 0 ↔ _
  constructor
  · intro h
    have e : appendZero (Fin.init u.val) = u.val := by
      unfold appendZero
      rw [← h,Fin.snoc_init_self]
    exact ⟨⟨Fin.init u.val,(M.append_cut _).mp (by rw [e]; exact u.property)⟩,Subtype.ext e⟩
  · rintro ⟨z,rfl⟩
    change appendZero z.val (Fin.last (m+1)) = 0
    simp [appendZero]

theorem ker_dimension (M : MarkedCharts v b A x q) (D : Div) (y : coeffRing K) (p c : ℕ)
    (ha : 0 < a) :
    finrank K (LinearMap.ker (M.project D y p a c a)) = finrank K (M.cut D y p a c (a-1)) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  rw [ker_project]
  apply LinearMap.finrank_range_of_inj
  exact fun _ _ h => Subtype.ext (appendZero_injective (congrArg Subtype.val h))

end MarkedCharts

end
end EPI.Incidence.Coble.TwoWeights
