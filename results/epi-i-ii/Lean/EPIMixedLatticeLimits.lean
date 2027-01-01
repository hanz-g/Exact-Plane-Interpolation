import EPIMixedResidualIdentities

/-! Pass to the real direction of a sequence in the ten-point lattice. -/
namespace EPI.Mixed
noncomputable section
set_option autoImplicit false
open EPI.Tail (r α β Z U ell0 floorSum)
open Filter Topology
open EPI.Incidence.Coble EPI.Incidence.Marked TwoWeights Cusp FastCurve
variable {D : Div} {P : Powers} {z : ℚ}


structure Along {ι : Type*} (l : Filter ι) (q : ι → Div)
    (m : ι → ℝ) (d : ℝ) (w : Ten → ℝ) : Prop where
  grows : Tendsto m l atTop
  deg : Tendsto (fun i => (q i).1 / m i) l (𝓝 d)
  mark : ∀ j, Tendsto (fun i => (q i).2 j / m i) l (𝓝 (w j))

variable {ι : Type*} {l : Filter ι} {q : ι → Div} {m : ι → ℝ}
  {d : ℝ} {w : Ten → ℝ} {a : ι → ℤ} {u : ℝ}

theorem Along.pairs (h : Along l q m d w) (A : Div) :
    Tendsto (fun i => pair (q i) A / m i) l (𝓝 (d*A.1 - ∑ j, w j*A.2 j)) := by
  have g := (h.deg.mul_const (A.1:ℝ)).sub
    (tendsto_finsetSum Finset.univ (fun j _ => (h.mark j).mul_const (A.2 j:ℝ)))
  simpa only [pair,Int.cast_sub,Int.cast_mul,Int.cast_sum,sub_div,Finset.sum_div,
    div_mul_eq_mul_div] using g

theorem Along.remove (h : Along l q m d w) (A : Div)
    (t : Tendsto (fun i => a i / m i) l (𝓝 u)) :
    Along l (fun i => q i - a i • A) m (d-u*A.1) (fun j => w j-u*A.2 j) := by
  refine ⟨h.grows,?_,fun j => ?_⟩
  · simpa only [Prod.fst_sub,Prod.smul_fst,smul_eq_mul,Int.cast_sub,Int.cast_mul,sub_div,
      div_mul_eq_mul_div] using h.deg.sub (t.mul_const (A.1:ℝ))
  · simpa only [Prod.snd_sub,Prod.smul_snd,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      Int.cast_sub,Int.cast_mul,sub_div,div_mul_eq_mul_div] using
        (h.mark j).sub (t.mul_const (A.2 j:ℝ))

theorem Along.fixed (h : Along l q m d w) (A : Div) :
    Along l (fun i => q i-A) m d w := by
  have t : Tendsto (fun i => ((1:ℤ):ℝ) / m i) l (𝓝 0) := by
    simp only [Int.cast_one,one_div]
    exact tendsto_inv_atTop_zero.comp h.grows
  simpa only [one_smul,zero_mul,sub_zero] using h.remove A (a:=fun _ => 1) t

theorem Along.data (h : Along l q m r (fun _ => 1)) :
    Tends l (numbers ∘ q) m := by
  refine ⟨h.grows,?_,?_,?_⟩
  · convert h.pairs canonical using 2
    · rfl
    simp [K₀,canonical,Ten]
    ring
  · convert h.pairs fast using 2
    · rfl
    simp [E₀,fast,systemClass,Ten,Fin.sum_univ_succ]
    ring
  · have s := (h.pairs slow).neg
    simp only [← neg_div,← Int.cast_neg] at s
    convert s using 2
    · rfl
    simp [X₀,slow,systemClass,Ten,Fin.sum_univ_succ]
    ring

end
end EPI.Mixed
