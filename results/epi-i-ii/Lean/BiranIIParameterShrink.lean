import BiranIISmoothIdeal
import BiranIIPullback

/-! A local parameter chosen in A after shrinking controls all
    orders computed in A; no global frame need be given on A. -/
namespace BiranII
open Module
noncomputable section
universe u
variable {K A : Type u} [Field K] [CharZero K] [CommRing A] [Algebra K A] [IsDomain A]
  (p : A →ₐ[K] K)
  (sep : ∀ a, (∀ z : A →ₐ[K] K, z a = 0) → a = 0)

include sep in
theorem parameter_shrink (c y : A) (hc : p c ≠ 0)
    (B : Type u) [CommRing B] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
    [IsLocalization.Away c B] (F : LocalCoordinates K B) (he : F.y = algebraMap A B y) :
    centerFun p y ≠ 0 ∧
    ∀ (n r : ℕ) (a : A), centerFun p y ^ r * a ∈ atPoint p ^ (r+n) → a ∈ atPoint p ^ n := by
  obtain ⟨q,rfl⟩ := open_select B c p hc
  have hc' : c ≠ 0 := fun e => hc (by rw [e,map_zero])
  have h := open_separates B c hc' sep
  let T := toFrame F id h
  have eq : algebraMap A B (centerFun (contractPoint A q) y) = centerFun q T.y := by
    change algebraMap A B (_ - _) = F.y - algebraMap K B (q F.y)
    rw [he,map_sub,← IsScalarTower.algebraMap_apply K A B]
    rfl
  refine ⟨fun e => parameter_nonzero T q (by rw [← eq,e,map_zero]),?_⟩
  intro n r a ha
  have e := (contracted_power c q _ _).mpr ha
  rw [map_mul,map_pow,eq] at e
  apply (contracted_power c q _ _).mp
  exact exceptional_cancel T q (cotangent_euler _ _ (local_span F id h q)) n r e

include sep in
theorem smooth_parameter (sm : smoothLift K A) (dim : ∀ z : A →ₐ[K] K, dimensionTwo z) :
    ∃ b ∈ atPoint p, b ≠ 0 ∧
    ∀ (n r : ℕ) (a : A), b ^ r * a ∈ atPoint p ^ (r+n) → a ∈ atPoint p ^ n := by
  obtain ⟨x,y,X,Y,hX,hY,hc⟩ := smooth_minor p sm (dim p)
  let B := Localization.Away (tangentMinor X Y x y)
  obtain ⟨F,_,he⟩ := local_minor _ x y X Y hX hY rfl dim B
  exact ⟨_,center_mem p y,parameter_shrink p sep _ y hc B F he⟩

end
end BiranII
