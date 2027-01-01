import EPIPaperICommonEffectiveMoving

/-! Two choices of an even fast power at every height, with one common speed envelope. -/

namespace EPI.Mixed.Effective.Twin
noncomputable section
set_option autoImplicit false
open EPI.Tail Finset
variable {g : Strip} {x y : Site} {i l : ℤ} {r : Bool} {f χ H W z : ℝ} {P : Powers}


section
/-! The same speed envelope on the entire enlarged integral rectangle, including both end residues. -/
structure Rectangle (x : Site) : Prop where
  scale : 2000000 ≤ x.M
  degree : 3.16227766016*x.M ≤ x.d ∧
    x.d ≤ 3.16227766017*x.M+0.163+0.000001807*x.M/(2*3.16227766016)
  mark : -0.000426*x.M ≤ x.t ∧ x.t ≤ 0.000348*x.M
  lattice : -28 ≤ x.s ∧ x.s ≤ 37+0.000102*x.M
  residue : -38 ≤ x.k ∧ x.k ≤ 75

theorem Rectangle.size (h : Rectangle x) : Size x := by
  rcases h with ⟨m,⟨d,e⟩,⟨t,u⟩,⟨a,b⟩,⟨c,f⟩⟩
  rw [← sub_le_iff_le_add',le_div_iff₀ (by norm_num : (0:ℝ)<2*3.16227766016)] at e
  norm_num at e
  constructor <;> repeat' apply And.intro
  all_goals
    simp only [Site.N,Site.old,Site.tf,Site.a,Site.b,Site.ell]
    linarith only [m,d,e,t,u,a,b,c,f]

theorem Rectangle.speed (h : Rectangle x) : Envelope x 4.22 0.008 (1/15) := by
  rcases h with ⟨m,⟨d,e⟩,⟨t,u⟩,⟨a,b⟩,⟨c,f⟩⟩
  rw [← sub_le_iff_le_add',le_div_iff₀ (by norm_num : (0:ℝ)<2*3.16227766016)] at e
  constructor
  all_goals
    simp only [Site.a,Site.b,Site.ell,Site.e]
    linarith only [m,d,e,t,u,a,b,c,f]

theorem Rectangle.room (h : Rectangle x) :
    17800 < x.ell ∧ 3700 < x.a ∧ 9000 < x.b ∧ |x.s| < 0.014*x.ell := by
  have e := h.size.ell.1
  exact ⟨by linarith only [e,h.scale],by linarith only [h.size.fast.1,h.scale],
    by linarith only [h.size.slow.1,h.scale],abs_lt.mpr (by
      constructor <;> linarith only [e,h.scale,h.lattice.1,h.lattice.2])⟩

theorem Rectangle.pos (h : Rectangle x) : 0 < x.ell := by linarith only [h.room.1]

theorem Rectangle.ratio (h : Rectangle x) : 2.37 < x.ratio ∧ x.ratio < 2.412 := by
  have p : 0 < x.a := by linarith only [h.room.2.1]
  rw [Site.ratio,lt_div_iff₀ p,div_lt_iff₀ p]
  exact h.size.ratio
end

section
/-! Use a second lift of the same residue, keeping the first marked order and the parity of the fast power. -/
def lift (r : Bool) (g : Strip) (i : ℤ) : ℤ :=
  if r then if (g.site i).s < 16 then rep i+38 else rep i-38 else rep i

def site (r : Bool) (g : Strip) (i : ℤ) : Site := ⟨g.M,g.d,g.t,g.start+i,lift r g i⟩

def orders (r : Bool) (g : Strip) (y : Data) (i : ℤ) : Powers :=
  let a := 2*((i-3*lift r g i)/38)
  ⟨a,y.k-11*a-lift r g i⟩

theorem even (r : Bool) (g : Strip) (y : Data) (i : ℤ) : 2 ∣ (orders r g y i).a :=
  dvd_mul_right _ _

theorem integer (r : Bool) (g : Strip) (y : Data) (i : ℤ) :
    (orders r g y i).a*19+3*lift r g i = i ∧
    11*(orders r g y i).a+(orders r g y i).b+lift r g i=y.k := by
  simp only [orders,lift,rep]
  split_ifs <;> omega

theorem change (r : Bool) (g : Strip) (i : ℤ) :
    -38 ≤ lift r g i ∧ lift r g i ≤ 75 ∧
    (lift r g i < 0 → 16 ≤ (site r g i).s) ∧
    (38 < lift r g i → (site r g i).s < 16) := by
  have b := rep_bounds i
  change -38 ≤ lift r g i ∧ lift r g i ≤ 75 ∧
    (lift r g i < 0 → 16 ≤ (g.site i).s) ∧ (38 < lift r g i → (g.site i).s < 16)
  unfold lift
  split_ifs with _ h
  · exact ⟨by omega,by omega,by omega,fun _ => h⟩
  · exact ⟨by omega,by omega,fun _ => le_of_not_gt h,by omega⟩
  exact ⟨by omega,by omega,by omega,by omega⟩

theorem distinct (g : Strip) (i l : ℤ) :
    lift false g i ≠ lift true g l ∧ |lift true g l-lift false g i| ≤ 75 := by
  have h := rep_bounds i
  have p := rep_bounds l
  rw [abs_le]
  simp only [lift,Bool.false_eq_true,ite_false,ite_true]
  split <;> omega

structure Range (g : Strip) : Prop where
  band : Band .large g
  scale : 2000000 ≤ g.M

theorem Range.box (h : Range g) (w : g.InRange .large i) (r : Bool) :
    Rectangle (site r g i) := by
  obtain ⟨a,b,_⟩ := change r g i
  refine ⟨h.scale,h.band.degree,h.band.mark,w,?_⟩
  change -38 ≤ (lift r g i:ℝ) ∧ (lift r g i:ℝ) ≤ 75
  exact_mod_cast And.intro a b

theorem triangle (r : Bool) (g : Strip) (i : ℤ) :
    0 ≤ J (site r g i).k ∧ J (site r g i).k ≤ 2850 := by
  obtain ⟨a,b,_⟩ := change r g i
  let k := (site r g i).k
  have y : -38 ≤ k ∧ k ≤ 75 := by
    change -38 ≤ (lift r g i:ℝ) ∧ (lift r g i:ℝ) ≤ 75
    exact_mod_cast And.intro a b
  have v : k ≤ -1 ∨ 0 ≤ k := by
    change (lift r g i:ℝ) ≤ -1 ∨ 0 ≤ (lift r g i:ℝ)
    exact_mod_cast (show lift r g i ≤ -1 ∨ 0 ≤ lift r g i by omega)
  change 0 ≤ k*(k+1)/2 ∧ k*(k+1)/2 ≤ 2850
  constructor
  · rcases v with u|u
    · exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith only [u])
        (by linarith only [u])) (by norm_num)
    positivity
  nlinarith only [y.1,y.2,mul_nonneg (sub_nonneg.mpr y.1) (sub_nonneg.mpr y.2)]
end

end
end EPI.Mixed.Effective.Twin
