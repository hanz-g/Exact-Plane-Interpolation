import EPI.MatchTaylor

/-! A noncancellation lemma for poles. The enlarged regular block is
triangular after reduction. Over the fraction field its action on the
graph of the singular part tests the desired minor. -/
namespace EPI.Polar
open Matrix Module LinearMap
noncomputable section
set_option autoImplicit false

variable {J : Type*} [Fintype J] [DecidableEq J]

variable {R K L : Type*} [CommRing R] [Field K] [Field L]

theorem graph_minor {A B D H X : Matrix J J L}
    (h : IsUnit (fromBlocks A H (-D) B)) (e : D * X = B) :
    (A * X + H).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,← mulVec_injective_iff_isUnit]
  have aux (v : J → L) : fromBlocks A H (-D) B *ᵥ Sum.elim (X *ᵥ v) v =
      Sum.elim ((A * X + H) *ᵥ v) 0 := by
    rw [fromBlocks_mulVec]
    change Sum.elim (A *ᵥ (X *ᵥ v)+ H *ᵥ v) ((-D) *ᵥ (X *ᵥ v)+B *ᵥ v) = _
    rw [add_mulVec,neg_mulVec,mulVec_mulVec,mulVec_mulVec,e,neg_add_cancel]
  intro v w hv
  have t := mulVec_injective_of_isUnit h ((aux v).trans ((congrArg
    (fun z => Sum.elim z (0 : J → L)) hv).trans (aux w).symm))
  exact funext fun i => congrFun t (Sum.inr i)

theorem blocks_map (u : R →+* K) (A B C D : Matrix J J R) :
    u.mapMatrix (fromBlocks A B C D) =
      fromBlocks (u.mapMatrix A) (u.mapMatrix B) (u.mapMatrix C) (u.mapMatrix D) := by
  ext i j
  cases i <;> cases j <;> rfl

theorem regular_minor (s : R →+* K) (u : R →+* L) (inj : Function.Injective u)
    (A B D H : Matrix J J R) (X : Matrix J J L)
    (a : (s.mapMatrix A).det ≠ 0) (b : (s.mapMatrix B).det ≠ 0)
    (d : s.mapMatrix D = 0) (e : u.mapMatrix D * X = u.mapMatrix B) :
    (u.mapMatrix A * X + u.mapMatrix H).det ≠ 0 := by
  apply graph_minor _ e
  rw [← map_neg,← blocks_map,Matrix.isUnit_iff_isUnit_det,← RingHom.map_det,isUnit_iff_ne_zero]
  intro z
  have y := congrArg s (inj (z.trans (map_zero u).symm))
  rw [RingHom.map_det,blocks_map,map_neg,d,neg_zero,det_fromBlocks_zero₂₁,map_zero] at y
  exact mul_ne_zero a b y

end
end EPI.Polar
