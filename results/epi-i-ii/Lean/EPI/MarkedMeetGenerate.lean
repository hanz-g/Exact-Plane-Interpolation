import EPI.MarkedMeetCodim

/-! Lifting the codimension-one calculation back to plane polynomials with all ten multiplicity and degree bounds retained. -/
namespace EPI.Incidence.Coble.MarkedMeet
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup
open EPI.Incidence.Coble.FastSmooth
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module EPI.Leading
open EPI.Incidence.Coble.Torsion
variable {K T : Type*} [Field K] [CommRing T] [Algebra K T]
variable {U V : Submodule K T} {g x r : T}
variable {a b c : Div} {v : Ten → K × K} {f j l m : R K} {z : Fin 2 → K}

theorem coefficient_zero (u : eval z f = 0) (h : eval z j = 0) (t : eval z m ≠ 0)
    {y : Coord f} (q : y ∈ W v f c) (k : K) (b : eval z l = 0)
    (e : res f j * y + k • res f m = res f l) : k = 0 := by
  obtain ⟨r,_,rfl⟩ := mem_W.mp q
  obtain ⟨s,o⟩ := res_zero.mp (show res f (j*r + k • m - l) = 0 by
    rw [map_sub,map_add,map_mul,map_smul,e,sub_self])
  have a := congrArg (eval z) o
  rw [smul_eq_C_mul,map_sub,map_add,map_mul,map_mul,map_mul,eval_C,u,h,b,zero_mul,
    zero_mul,zero_add,sub_zero] at a
  exact (mul_eq_zero.mp a).resolve_right t

theorem generate_through (u : Actual v a f) (p : Prime f)
    (l' : j ∈ sections v b) (e : ¬ f ∣ j) (h : 0 ≤ b.1) (k : 0 ≤ c.1)
    (s : finrank K (W v f (b+c)) = finrank K (W v f c) + 1)
    (uf : eval z f = 0) (uj : eval z j = 0)
    (w : m ∈ sections v (b+c)) (um : eval z m ≠ 0)
    (t : l ∈ sections v (b+c)) (ul : eval z l = 0) :
    ∃ r ∈ sections v (b+c-a), ∃ y ∈ sections v c, l = f*r + j*y := by
  let := in_domain p
  have x : res f j ∈ W v f b := mem_W.mpr ⟨_,l',rfl⟩
  have a : res f m ∈ W v f (b+c) := mem_W.mpr ⟨_,w,rfl⟩
  obtain ⟨v',i,c',b'⟩ := supplement (mt res_zero.mp e)
    (fun _ q => restriction_mul h k x q) a
    (fun _ q k' d => coefficient_zero (l:=0) uf uj um q k' (map_zero _)
      (d.trans (map_zero _).symm)) s (show res f l ∈ _ from mem_W.mpr ⟨_,t,rfl⟩)
  have zero := coefficient_zero uf uj um i c' ul b'
  rw [zero,zero_smul,add_zero] at b'
  obtain ⟨y,yc,rfl⟩ := mem_W.mp i
  obtain ⟨r,o⟩ := res_zero.mp (show res f (l-j*y) = 0 by rw [map_sub,map_mul,b',sub_self])
  have m' := (sections v (b+c)).sub_mem t (sections_mul h k l' yc)
  rw [o] at m'
  exact ⟨r,u.divide (add_nonneg h k) m',y,yc,sub_eq_iff_eq_add.mp o⟩

end
end EPI.Incidence.Coble.MarkedMeet
