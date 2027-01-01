import BiranIISites
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! The actual original pointMotion (and harmless scalar zoom) covers
the true nonempty big cell of invertible two-coordinate changes.
The lower-left matrix entry being nonzero is the only chart
restriction; over an algebraically closed field a square root
normalizes the determinant. This identifies the original selected
binary motions with the ordinary PGL₂ gluing parameter, not just an
abstract transversality family. -/
namespace BiranII.NativeActualPointMotionBigCell
open BiranII
set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]

theorem actual_pointMotion_inverse_coordinate_readback (a b t : k) (ht : t ≠ 0)
    (p : k × k) :
    (pointMotion a b t ht).symm p =
      (t*p.2+a*(t⁻¹*(p.1-b*p.2)),t⁻¹*(p.1-b*p.2)) := rfl

theorem actual_invertible_point_change_on_big_cell [IsAlgClosed k]
    (A B C D : k) (hC : C ≠ 0) (hdet : A*D-B*C ≠ 0) :
    ∃ a b t u : k, ∃ ht : t ≠ 0, ∃ _hu : u ≠ 0,
      ∀ p : k × k,
        zoom u (pointMotion a b t ht).symm p =
          (A*p.1+B*p.2,C*p.1+D*p.2) := by
  obtain ⟨u,huSq⟩ := IsAlgClosed.exists_pow_nat_eq (-(A*D-B*C)) (by decide : 0 < 2)
  have hu : u ≠ 0 := by
    intro h
    have hz : -(A*D-B*C) = 0 := by simpa [h] using huSq.symm
    exact hdet (neg_eq_zero.mp hz)
  let a := A/C
  let b := -D/C
  let t := u/C
  have ht : t ≠ 0 := div_ne_zero hu hC
  have hct : u*t⁻¹ = C := by
    dsimp [t]
    field_simp
  have hut : u*t = -(A*D-B*C)/C := by
    dsimp [t]
    rw [← mul_div_assoc,← pow_two,huSq]
  refine ⟨a,b,t,u,ht,hu,?_⟩
  intro p
  change u • ((pointMotion a b t ht).symm p) = _
  rw [actual_pointMotion_inverse_coordinate_readback]
  apply Prod.ext
  · change u*(t*p.2+a*(t⁻¹*(p.1-b*p.2))) = A*p.1+B*p.2
    calc
      _ = (u*t)*p.2+(u*t⁻¹)*a*p.1-(u*t⁻¹)*a*b*p.2 := by ring
      _ = (-(A*D-B*C)/C)*p.2+C*a*p.1-C*a*b*p.2 := by rw [hut,hct]
      _ = _ := by
        dsimp [a,b]
        field_simp; ring
  · change u*(t⁻¹*(p.1-b*p.2)) = C*p.1+D*p.2
    calc
      _ = (u*t⁻¹)*p.1-(u*t⁻¹)*b*p.2 := by ring
      _ = C*p.1-C*b*p.2 := by rw [hct]
      _ = _ := by
        dsimp [b]
        field_simp; ring

end
end BiranII.NativeActualPointMotionBigCell
