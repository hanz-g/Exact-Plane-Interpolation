import BiranIIIndependentCoordinates

/-! A determinant certificate for an actual local smooth chart. -/
namespace BiranII
noncomputable section
universe u
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]

def tangentMinor (X Y : Module.End K A) (a b : A) := X a * Y b - X b * Y a

theorem smooth_minor (p : A →ₐ[K] K) (sm : smoothLift K A) (hd : dimensionTwo p) :
    ∃ (a b : A) (X Y : Module.End K A),
      derivationRule X ∧ derivationRule Y ∧ p (tangentMinor X Y a b) ≠ 0 := by
  obtain ⟨a,b,D,E,h⟩ := independent_coordinates p hd
  obtain ⟨X,hX,hx⟩ := lift_tangent p D.val sm D.property
  obtain ⟨Y,hY,hy⟩ := lift_tangent p E.val sm E.property
  exact ⟨a,b,X,Y,hX,hY,by simpa only [tangentMinor,map_sub,map_mul,hx,hy] using h⟩

end
end BiranII
