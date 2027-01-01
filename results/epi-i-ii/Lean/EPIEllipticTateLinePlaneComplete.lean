import EPIEllipticTateLinePlaneOrdinate

/-! Orders zero, one and three are the three independent jumps of the line system. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open TauCeti Module LinearMap
variable {K : Type*} [NormedField K] [CompleteSpace K] {q a b c u : Kˣ}
    {d e : ℕ} (hq : ‖(q : K)‖ < 1)

variable [IsUltrametricDist K] [CharZero K] {p : Kˣ}
open PowerSeries
open scoped Pointwise
local notation "V₃" => Space q (-1) 3
variable {hq} (r : PlaneCoordinates q hq)
open EPI.Elliptic.MarkedChart


theorem PlaneCoordinates.complete {U : Submodule K V₃}
    (z : r.z ∈ U) (x : r.x ∈ U) (y : r.y ∈ U) : U = ⊤ := by
  let L := readTheta hq 1 (-1) (show 0 < 3 by decide)
  have d : finrank K V₃ = 3 := finrank_tateThetaCoefficients _ _ _ (by decide)
  let _ : Module.Finite K V₃ := Module.finite_of_finrank_pos (by omega)
  let W := U.map L
  have hz : Occurs W 3 := ⟨_,⟨_,z,rfl⟩,r.z_order⟩
  have hx : Occurs W 1 := ⟨_,⟨_,x,rfl⟩,r.x_order⟩
  have hy : Occurs W 0 := ⟨_,⟨_,y,rfl⟩,r.y_order⟩
  have u := Submodule.finrank_mono (cut_le W 0)
  have a := hy.jump (e:=1) (by decide)
  have b := hx.jump (e:=3) (by decide)
  have c := hz.jump (e:=4) (by decide)
  have w : finrank K W ≤ finrank K U := Submodule.finrank_map_le L U
  have v := Submodule.finrank_le U
  exact Submodule.eq_top_of_finrank_eq (by omega)

theorem PlaneCoordinates.lines (f : V₃) :
    ∃ a b c : K, f = a • r.z + b • r.x + c • r.y := by
  let U : Submodule K V₃ := {
    carrier := {x | ∃ a b c : K, x = a • r.z + b • r.x + c • r.y}
    zero_mem' := ⟨0,0,0,by simp⟩
    add_mem' := by
      rintro _ _ ⟨a,b,c,rfl⟩ ⟨d,e,g,rfl⟩
      exact ⟨a+d,b+e,c+g,by simp only [add_smul]; abel⟩
    smul_mem' := by
      rintro k _ ⟨a,b,c,rfl⟩
      exact ⟨k*a,k*b,k*c,by rw [smul_add,smul_add,smul_smul,smul_smul,smul_smul]⟩ }
  have h : U = ⊤ := r.complete ⟨1,0,0,by simp⟩ ⟨0,1,0,by simp⟩ ⟨0,0,1,by simp⟩
  exact show f ∈ U by rw [h];exact Submodule.mem_top

end
end EPI.Elliptic.TateLine
