import EPI.UpperFirst
import EPI.Pell

/-! Numerical identity and an interpolation criterion above the strip
on the original plane. The right-hand side is the Euler characteristic. -/
namespace EPI.Roster.Upper
open EPI.Sextic.Sample EPI.Roster.Rect EPI.Roster.Transform Polynomial
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
open Matrix Module LinearMap

open EPIShared.ActualAtSitesMatrix BiranII EPI.Sextic
open EPI.Roster.Five EPI.Roster.Direct
variable {d m H P T w U : ℕ}

theorem count_identity (a : Parameters d m H P T w U) :
    (((H+1)*(P+1) : ℕ) : ℤ)+9+(((w+1)*(w+2)/2 : ℕ) : ℤ) =
      χ d m + cost H U + 6*w := by
  let q : ℤ := ↑(d/6)
  have ht : (T : ℤ) = 2*q-m := by unfold q;have := a.order;omega
  have hp : (P : ℤ) = q+20*H-20*T := by unfold q;have := a.degree;omega
  have hh : (H : ℤ) = 6*(d : ℤ)+2*q-20*m := by unfold q;have := a.height;omega
  have hw : (w : ℤ) = d-6*q := by unfold q;have := a.residue;omega
  have hu : (U : ℤ) = 2*(H : ℤ)-T := by simpa using a.opposite
  have k : 2*(((w+1)*(w+2)/2 : ℕ) : ℤ) = (w+1:ℤ)*(w+2) := by
    have r := congrArg (fun z : ℕ => (z : ℤ)) (tri_double (w+1))
    have t : tri (w+1) = (w+1)*(w+2)/2 := by
      rw [show w+2 = w+1+1 by omega,← tri_double]
      omega
    rw [t] at r
    push_cast at r
    exact r
  apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
  rw [mul_add,mul_add, k, mul_add 2 (χ d m + _),mul_add 2 (χ d m),χ_twice]
  unfold cost
  push_cast
  rw [hu,hp,hh,ht,hw]
  ring

theorem criterion (a : Parameters d m H P T w U)
    (u : 0 < U) (height : 2*((U+1)/2) ≤ H) (width : 19+(U+1)/2 ≤ P) :
    genericDim (fun _ : Fin 10 => m) (d+1) ≤ (χ d m).toNat := by
  have hw : w ≤ 5 := by have := a.residue;omega
  have size : H+2*P = 20*U+6*w := by
    obtain ⟨_,_,_,_,_⟩ := a
    omega
  have b := plane_le_target (0 : Ω) a.residue a.order a.height
  rw [target,show param (0 : Ω) = coords Ω by ext;exact add_zero _] at b
  have c := b.trans (Transform.dimension_le (coords_regular Ω) (phi_unit Ω)
    a.degree a.opposite (Upper.limit H U) w)
  have g := first_bound Ω hw u size height width
  have y := count_identity a
  omega

end
end EPI.Roster.Upper
