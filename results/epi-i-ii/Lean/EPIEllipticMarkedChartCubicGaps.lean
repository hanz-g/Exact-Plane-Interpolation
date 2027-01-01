import EPIEllipticMarkedChartGaps

/-! The cube of the flex net. The missing pole order is the unique gap in the genus-one sequence. -/
namespace EPI.Elliptic.MarkedChart
noncomputable section
set_option autoImplicit false
open Module LinearMap PowerSeries ProductTest
open scoped Pointwise
variable {S : Type*} [Field S]
variable {A B U V : Submodule S (PowerSeries S)} {a b x y : PowerSeries S} {d e : ℕ}

theorem cube_full (h : A ≤ B) (b : finrank S B = 9)
    (p0 : Occurs A 0)
    (p1 : Occurs A 1)
    (p2 : Occurs A 2)
    (p3 : Occurs A 3)
    (p4 : Occurs A 4)
    (p5 : Occurs A 5)
    (p6 : Occurs A 6)
    (p7 : Occurs A 7)
    (p9 : Occurs A 9) : A = B := by
  let _ : Module.Finite S B := Module.finite_of_finrank_pos (by omega)
  let _ := Module.Finite.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h)
  apply Submodule.eq_of_le_of_finrank_le h
  have u := Submodule.finrank_mono (cut_le A 0)
  have h0 := p0.jump (e:=1) (by decide)
  have h1 := p1.jump (e:=2) (by decide)
  have h2 := p2.jump (e:=3) (by decide)
  have h3 := p3.jump (e:=4) (by decide)
  have h4 := p4.jump (e:=5) (by decide)
  have h5 := p5.jump (e:=6) (by decide)
  have h6 := p6.jump (e:=7) (by decide)
  have h7 := p7.jump (e:=9) (by decide)
  have h9 := p9.jump (e:=10) (by decide)
  omega

end
end EPI.Elliptic.MarkedChart
