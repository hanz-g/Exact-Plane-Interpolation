import EPI.TorsionStrictRank

/-! If one extra column survives modulo the specialized image, a generic two-column relation can be normalized and reflected. The specialized relation only uses coordinates of the original ring. -/
namespace EPI.Incidence.Coble.Torsion
noncomputable section
set_option autoImplicit false
open Finset Module
variable {K L S : Type*} [Field K] [Field L] [CommRing S]
open Matrix EPIShared.MarkedRankOpen
variable {p : Place S K L} {ι τ : Type*} [Fintype ι] [Fintype τ]
    {A : Matrix τ ι K} {B : Matrix τ ι L}

variable {u z : τ → K} {v y : τ → L}

omit [Fintype τ] in
theorem append_apply (A : Matrix τ ι K) (u : τ → K) (c : Option ι → K) :
    (appendColumn A u).mulVec c = c none • u + A.mulVec (fun i => c (some i)) := by
  funext i
  simp [Matrix.mulVec,dotProduct,Fintype.sum_option,appendColumn,mul_comm]

omit [Fintype τ] in
theorem isolated (l : u ∉ LinearMap.range A.mulVecLin) (a : K) (c : ι → K)
    (e : A.mulVec c = a • u) : a = 0 := by
  by_contra b
  exact l ⟨a⁻¹ • c,by rw [mulVecLin_apply,mulVec_smul,e,inv_smul_smul₀ b]⟩

omit [Fintype τ] in
theorem append_injective (h : Function.Injective A.mulVec)
    (l : u ∉ LinearMap.range A.mulVecLin) :
    Function.Injective (appendColumn A u).mulVec := by
  intro a b e
  let c := a - b
  have j : (appendColumn A u).mulVec c = 0 := by rw [show c = a-b from rfl,mulVec_sub,e,sub_self]
  rw [append_apply] at j
  have q := eq_neg_of_add_eq_zero_right j
  rw [← neg_smul] at q
  have t := neg_eq_zero.mp (isolated l _ _ q)
  rw [t,zero_smul,zero_add] at j
  have d := h (j.trans (mulVec_zero _).symm)
  apply sub_eq_zero.mp
  change c = 0
  funext i
  cases i with
  | none => exact t
  | some i => exact congrFun d i

omit [Fintype ι] [Fintype τ] in
theorem Entries.append (p' : Entries p A B) (l : ∀ i, Related p (u i) (v i)) :
    Entries p (appendColumn A u) (appendColumn B v) := by
  rintro i (_|j)
  · exact l i
  exact p' i j

theorem Entries.normalize_line (p' : Entries p A B) (h : Function.Injective A.mulVec)
    (l : u ∉ LinearMap.range A.mulVecLin) (r : ∀ i, Related p (u i) (v i))
    (t : ∀ i, Related p (z i) (y i)) {a b : L} (n : a ≠ 0 ∨ b ≠ 0)
    {c : ι → L} (e : B.mulVec c = a • y + b • v) :
    a ≠ 0 ∧ ∃ d : K, Related p d (a⁻¹*b) ∧ z + d • u ∈ LinearMap.range A.mulVecLin := by
  have k := append_injective h l
  have i := p'.append r
  let f : Option ι → L := fun i => Option.elim i (-b) c
  have m : (appendColumn B v).mulVec f = a • y := by
    rw [append_apply]
    change (-b) • v + B.mulVec c = _
    rw [e,neg_smul]
    abel
  have b' : a ≠ 0 := by
    intro w
    rw [w,zero_smul] at m
    have j := (i.injective k) (m.trans (mulVec_zero _).symm)
    exact n.resolve_left (not_not.mpr w) (neg_eq_zero.mp (show -b = 0 from congrFun j none))
  have s : (appendColumn B v).mulVec (a⁻¹ • f) = y := by
    rw [mulVec_smul,m,inv_smul_smul₀ b']
  obtain ⟨g,q,d⟩ := i.coordinates k t _ s
  refine ⟨b',-g none,?_,fun j => g (some j),?_⟩
  · have j := (Related.zero p).sub (d none)
    simpa [f,smul_eq_mul] using j
  · rw [append_apply] at q
    rw [mulVecLin_apply,← q,neg_smul]
    abel

end
end EPI.Incidence.Coble.Torsion
