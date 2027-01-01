import BiranIILocalTangent

/-! Coordinates exist after shrinking around a specified centre, with
    no input derivatives or étale parametrization. -/
namespace BiranII
noncomputable section
universe u
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]

theorem local_minor (c x y : A) (X Y : Module.End K A)
    (hX : derivationRule X) (hY : derivationRule Y)
    (hc : c = tangentMinor X Y x y)
    (dim : ∀ p : A →ₐ[K] K, dimensionTwo p)
    (B : Type u) [CommRing B] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
    [IsLocalization.Away c B] :
    ∃ F : LocalCoordinates K B, F.x = algebraMap A B x ∧ F.y = algebraMap A B y := by
  obtain ⟨G,hG,eG⟩ := extend_derivation B c X hX
  obtain ⟨H,hH,eH⟩ := extend_derivation B c Y hY
  have e : tangentMinor G H (algebraMap A B x) (algebraMap A B y) = algebraMap A B c := by
    rw [tangentMinor,eG,eG,eH,eH]
    rw [hc,tangentMinor,map_sub,map_mul,map_mul]
  obtain ⟨D,E,hD,hE,hx,hy,hz,ht⟩ := combo_dual G H (algebraMap A B x)
    (algebraMap A B y) (IsLocalization.Away.invSelf c) hG hH (by
      rw [e,IsLocalization.Away.mul_invSelf])
  exact ⟨⟨_,_,D,E,hD,hE,hx,hy,hz,ht,local_tangent c x y dim D E hD hE hx hy hz ht⟩,
    rfl,rfl⟩

theorem smooth_open (p : A →ₐ[K] K) (sm : smoothLift K A)
    (dim : ∀ z : A →ₐ[K] K, dimensionTwo z) :
    ∃ c : A, p c ≠ 0 ∧ ∀ (B : Type u) [CommRing B] [Algebra K B] [Algebra A B]
      [IsScalarTower K A B] [IsLocalization.Away c B], Nonempty (LocalCoordinates K B) := by
  obtain ⟨x,y,X,Y,hX,hY,hc⟩ := smooth_minor p sm (dim p)
  refine ⟨_,hc,?_⟩
  intro B _ _ _ _ _
  obtain ⟨F,_⟩ := local_minor _ x y X Y hX hY rfl dim B
  exact ⟨F⟩
end
end BiranII
