import BiranIIExtendDerivation

/-! Inverting the tangent minor turns the two derivations into a
    dual basis for the two selected coordinates. -/
namespace BiranII
noncomputable section
universe u
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]

def tangentCombo (X Y : Module.End K A) (a b : A) : Module.End K A :=
  a • X - b • Y

theorem combination_rule (X Y : Module.End K A)
    (h : derivationRule X) (g : derivationRule Y) (a b : A) :
    derivationRule (tangentCombo X Y a b) := by
  intro c d
  change a*X (c*d) - b*Y (c*d) =
    (a*X c - b*Y c)*d + c*(a*X d - b*Y d)
  rw [h,g]
  ring

theorem combo_dual (X Y : Module.End K A) (x y s : A)
    (h : derivationRule X) (g : derivationRule Y)
    (he : tangentMinor X Y x y * s = 1) :
    ∃ D E : Module.End K A, derivationRule D ∧ derivationRule E ∧
      D x = 1 ∧ D y = 0 ∧ E x = 0 ∧ E y = 1 := by
  refine ⟨_,_,combination_rule X Y h g (s*Y y) (s*X y),
    combination_rule Y X g h (s*X x) (s*Y x),?_,?_,?_,?_⟩
  · change s*Y y*X x - s*X y*Y x = 1
    rw [← he]
    unfold tangentMinor
    ring
  · change s*Y y*X y - s*X y*Y y = 0
    ring
  · change s*X x*Y x - s*Y x*X x = 0
    ring
  · change s*X x*Y y - s*Y x*X y = 1
    rw [← he]
    unfold tangentMinor
    ring

end
end BiranII
