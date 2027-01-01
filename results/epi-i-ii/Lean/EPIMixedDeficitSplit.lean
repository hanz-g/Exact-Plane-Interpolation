import EPIMixedNominalSpeed

/-! The two integral deficits for general intersection data and the exact endpoint correction. -/
namespace EPI.Mixed
noncomputable section
set_option autoImplicit false
open EPI.Tail Filter Topology

def Data.ef (y : Data) (P : Powers) (z : ℝ) : ℤ :=
  floorSum P.b z - P.a*(2*y.e+9*P.a-11)/2

def Data.es (y : Data) (P : Powers) (z : ℝ) : ℤ :=
  P.b*(2*P.a+2*y.x-P.b+1)/2 - floorSum P.b z

theorem Data.ef_twice (y : Data) (P : Powers) (z : ℝ) :
    2*y.ef P z = 2*floorSum P.b z-P.a*(2*y.e+9*P.a-11) := by
  rw [ef,show P.a*(2*y.e+9*P.a-11) = 9*(P.a*(P.a+1))+2*(P.a*(y.e-10)) by ring]
  have := parity P.a
  omega

theorem Data.es_twice (y : Data) (P : Powers) (z : ℝ) :
    2*y.es P z = P.b*(2*P.a+2*y.x-P.b+1)-2*floorSum P.b z := by
  rw [es,show P.b*(2*P.a+2*y.x-P.b+1) =
    2*(P.b*(P.a+y.x+1))-P.b*(P.b+1) by ring]
  have := parity P.b
  omega

theorem Data.split (y : Data) (P : Powers) (z : ℝ) :
    ((y.ef P z:ℝ) + (y.es P z:ℝ)) = y.deficit P := by
  have t := congrArg (Int.cast : ℤ → ℝ) (y.ef_twice P z)
  have u := congrArg (Int.cast : ℤ → ℝ) (y.es_twice P z)
  push_cast at t u
  unfold deficit change
  linear_combination t/2+u/2

theorem Data.fast_identity (y : Data) (P : Powers) (z : ℝ)
    (ha : 0 < P.a) (hb : 0 ≤ P.b) :
    (y.ef P z:ℝ)/P.a =
      1+z*P.ratio^2/2 - (1-z)*P.ratio/2 - y.nominal P z -
        P.ratio * discrepancy P.b.toNat z := by
  have a : (0:ℝ) < P.a := by exact_mod_cast ha
  have t := congrArg (Int.cast : ℤ → ℝ) (y.ef_twice P z)
  push_cast at t
  rw [floor_double hb] at t
  unfold nominal Powers.ratio τ
  linear_combination (norm := (field_simp; ring)) t/(2*(P.a:ℝ))

end
end EPI.Mixed
