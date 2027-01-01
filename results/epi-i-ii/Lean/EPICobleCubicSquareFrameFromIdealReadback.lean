import EPICobleCubicSquareRegularFrame

/-! It is enough that the actual total sextic coefficient generate the
same ideal as e²g. There is no need to equate two independently
chosen Cartier generators. The section remains the unique F/C². -/
noncomputable section
namespace EPI.CobleCubicSquareRegularFrame
universe u
set_option autoImplicit false

theorem cubic_square_unique_frame_of_total_ideal_readback
    {R : Type u} [CommRing R] (F C e d g : R)
    (hC : C = e*d) (hF : Ideal.span (Set.singleton F) = Ideal.span (Set.singleton (e^2*g)))
    (he : IsRegular e) (hd : IsUnit d) :
    ∃! w : R, C^2*w = F ∧ Ideal.span (Set.singleton w) = Ideal.span (Set.singleton g) := by
  obtain ⟨b,hb⟩ := Ideal.span_singleton_le_span_singleton.mp hF.le
  obtain ⟨a,ha⟩ := Ideal.span_singleton_le_span_singleton.mp hF.ge
  let G := g*b
  have hFG : F = e^2*G := hb.trans (mul_assoc _ _ _)
  have hGA : g = G*a := (he.pow 2).left (ha.trans
    ((congrArg (fun f : R => f*a) hFG).trans (mul_assoc _ _ _)))
  have hSpan : Ideal.span (Set.singleton G) = Ideal.span (Set.singleton g) :=
    le_antisymm (Ideal.span_singleton_le_span_singleton.mpr ⟨b,rfl⟩)
      (Ideal.span_singleton_le_span_singleton.mpr ⟨a,hGA⟩)
  obtain ⟨w,hw,hwUnique⟩ := cubic_square_unique_residual_generator F C e d G hC hFG he hd
  exact ⟨w,⟨hw.1,hw.2.trans hSpan⟩,fun z hz => hwUnique z ⟨hz.1,hz.2.trans hSpan.symm⟩⟩

end EPI.CobleCubicSquareRegularFrame
