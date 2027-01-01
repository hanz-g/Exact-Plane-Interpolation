import BiranIITangent

/-! The bracket of two lifts of the coordinate derivations is zero:
    its values on x,y vanish and point derivations separate it. -/
namespace BiranII
open Module
noncomputable section
variable {K A U : Type*} [Field K] [CommRing A] [Algebra K A]

theorem bracket_rule (X Y : Module.End K A)
    (hx : derivationRule X) (hy : derivationRule Y) : derivationRule (X*Y - Y*X) := by
  intro a b
  change X (Y (a*b)) - Y (X (a*b)) =
    (X (Y a)-Y (X a))*b + a*(X (Y b)-Y (X b))
  rw [hy,hx a b,map_add,map_add,hx,hx,hy,hy]
  ring

structure LocalCoordinates (K A : Type*) [Field K] [CommRing A] [Algebra K A] where
  x : A
  y : A
  X : Module.End K A
  Y : Module.End K A
  hx : derivationRule X
  hy : derivationRule Y
  xx : X x = 1
  xy : X y = 0
  yx : Y x = 0
  yy : Y y = 1
  unramified : ∀ p : A →ₐ[K] K, tangentTest p x y

variable (c : LocalCoordinates K A) (ev : U → A →ₐ[K] K)
  (sep : ∀ a, (∀ z, ev z a = 0) → a = 0)

include sep in
theorem bracket_vanish : Commute c.X c.Y := by
  have x1 : c.X 1 = 0 := by simpa using derivation_constant c.X c.hx 1
  have y1 : c.Y 1 = 0 := by simpa using derivation_constant c.Y c.hy 1
  have h : c.X*c.Y-c.Y*c.X = 0 := by
    apply LinearMap.ext
    intro a
    apply sep
    intro u
    refine c.unramified (ev u) _ (tangent_derivation _ _ (bracket_rule _ _ c.hx c.hy)) ?_ ?_ a
    · change ev u (c.X (c.Y c.x) - c.Y (c.X c.x)) = 0
      simp [c.yx,c.xx,y1]
    · change ev u (c.X (c.Y c.y) - c.Y (c.X c.y)) = 0
      simp [c.yy,c.xy,x1]
  exact sub_eq_zero.mp h

def toFrame : Frame K A :=
  ⟨c.X,c.Y,c.hx,c.hy,bracket_vanish c ev sep,c.x,c.y,c.xx,c.xy,c.yx,c.yy⟩

theorem local_span (u : U) : cotangentSpan (toFrame c ev sep) (ev u) :=
  tangent_span (ev u) _ (c.unramified _)
end
end BiranII
