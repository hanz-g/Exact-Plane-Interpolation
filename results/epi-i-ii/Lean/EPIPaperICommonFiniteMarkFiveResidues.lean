import EPIPaperICommonFiniteMarkTwoHeights

/-! Read the five conjugation-invariant products from the original twenty digits. Only ordinary powers and exact congruences. -/

namespace EPI.Elliptic.FiniteMark
noncomputable section
set_option autoImplicit false
open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Marked
open EPI.Mixed Finset
open scoped Classical
variable {D : Coble.Div} {n : ℕ} {σ : Fin 9 → Fin 9}
  {a b c d : Fld} {z : ℝ} {e : ℤ}


section
/-! A principal unit of exact order 13^19 in the existing twenty-digit base. -/
open EPI.Incidence.Coble.FastCurve
abbrev Base := ZMod (13^20)
abbrev embed := algebraMap Base R₂₀

def basis : Baseˣ :=
  ⟨2019541981652074319142,13372073240935052869057,by decide +kernel,by decide +kernel⟩

theorem basis_order : orderOf basis = 13 ^ 19 := by
  apply orderOf_eq_prime_pow (p:=13) (n:=18)
  · intro q
    have e := congrArg Units.val q
    rw [Units.val_pow_eq_pow_val] at e
    exact (by decide +kernel : ((2019541981652074319142 : Base) ^ (13^18:ℕ)) ≠ 1) e
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  exact (by decide +kernel : ((2019541981652074319142 : Base) ^ (13^19:ℕ)) = 1)

theorem embed_injective : Function.Injective embed := by
  intro x y h
  exact congrArg QuadraticAlgebra.re h

def character (i : ℤ) : R₂₀ := embed (basis^i).val

theorem character_add (i j : ℤ) : character (i+j) = character i * character j := by
  rw [character,character,character,zpow_add,Units.val_mul,map_mul]

theorem character_zero (i : ℤ) : character i = 1 ↔ (13:ℤ)^19 ∣ i := by
  rw [character,← map_one embed,embed_injective.eq_iff]
  change (basis^i).val = (1:Baseˣ).val ↔ _
  rw [Units.val_inj,← orderOf_dvd_iff_zpow_eq_one,basis_order]
  push_cast
  rfl
end

section
/-! Record the residue of an integral unit by its two actual maps. Division is checked by cross multiplication. -/
variable {r s : R₂₀}

def Digit (a : Fld) (r : R₂₀) := ∃ x : Oˣ, realize x = loc a ∧ high x = r

theorem Digit.unique (h : Digit a r) (k : Digit a s) : r = s := by
  obtain ⟨x,p,q⟩ := h
  obtain ⟨y,l,t⟩ := k
  exact q.symm.trans ((congrArg high (realize_injective (p.trans l.symm))).trans t)

theorem Digit.mul (h : Digit a r) (k : Digit b s) : Digit (a*b) (r*s) := by
  obtain ⟨x,p,q⟩ := h
  obtain ⟨y,u,v⟩ := k
  exact ⟨x*y,by rw [Units.val_mul,map_mul,p,u,map_mul],by rw [Units.val_mul,map_mul,q,v]⟩

theorem Digit.div (h : Digit a r) (k : Digit b s) {t : R₂₀} (u : t*s = r) : Digit (a/b) t := by
  obtain ⟨x,p,q⟩ := h
  obtain ⟨y,l,n⟩ := k
  refine ⟨x/y,?_,?_⟩
  · apply mul_right_cancel₀ (y.isUnit.map realize).ne_zero
    rw [← map_mul,← Units.val_mul,div_mul_cancel,p,l,← map_mul,div_mul_cancel₀]
    intro a
    exact (y.isUnit.map realize).ne_zero (by rw [l,a,map_zero])
  apply (y.isUnit.map high).mul_right_cancel
  rw [← map_mul,← Units.val_mul,div_mul_cancel,q,n,u]

theorem Digit.pow (h : Digit a r) (n : ℕ) : Digit (a^n) (r^n) := by
  obtain ⟨x,p,q⟩ := h
  exact ⟨x^n,by rw [Units.val_pow_eq_pow_val,map_pow,p,map_pow],
    by rw [Units.val_pow_eq_pow_val,map_pow,q]⟩

theorem Digit.one : Digit 1 1 := ⟨1,by simp,by simp⟩

theorem Digit.nat (n : ℕ) (p : (n:ZMod 13) ≠ 0) : Digit n n := by
  have h : IsUnit (n:O) := is_unit (by
    rw [map_natCast]
    intro e
    apply p
    simpa only [QuadraticAlgebra.re_natCast,QuadraticAlgebra.re_zero] using
      congrArg QuadraticAlgebra.re e)
  exact ⟨h.unit,by change realize (n:O) = _;rw [map_natCast,map_natCast],
    by change high (n:O) = _;rw [map_natCast]⟩

theorem point_digit (i : Incidence.Index) : Digit (modelPoint i) (seed Base i) := by
  have p : ∀ i, start i ≠ 0 := by decide +kernel
  have h : IsUnit (solution i) := is_unit (by rw [show red (solution i) = _ from congrFun residue i]; exact p i)
  exact ⟨h.unit,rfl,congrFun accuracy i⟩

def prodAt (x : Point Fld) (i : Fin 9) := contact x (node i).1 * contact x (node i).2

def residueAt (i : Fin 9) : R₂₀ :=
  contact (seed Base) (node i).1 * contact (seed Base) (node i).2

theorem local_prod (i : Fin 9) : Digit (prodAt modelPoint i) (residueAt i) :=
  (point_digit (Fin.natAdd 11 (node i).1)).mul (point_digit (Fin.natAdd 11 (node i).2))
end

section
/-! A multiplicative check on algebraic units gives one integral congruence. Only ordinary integer powers are tested. -/
def Reading (a : Fld) (i : ℤ) := Digit (a^168) (character i)
variable {i j : ℤ}

theorem Reading.start {x : Base} {m : ℕ} (p : Digit a (embed x))
    (e : x^168 = basis.val^m) : Reading a m := by
  unfold Reading character
  rw [zpow_natCast,Units.val_pow_eq_pow_val,← e,map_pow]
  exact p.pow _

theorem Reading.mul (r : Reading a i) (s : Reading b j) : Reading (a*b) (i+j) := by
  rw [Reading,character_add,mul_pow]
  exact Digit.mul r s

theorem Reading.pow (r : Reading a i) (m : ℤ) : Reading (a^m) (i*m) := by
  obtain ⟨x,p,q⟩ := r
  refine ⟨x^m,?_,?_⟩
  · rw [eval_pow,p,← map_zpow₀]
    congr 1
    rw [← zpow_natCast a,← zpow_natCast (a^m),← zpow_mul,← zpow_mul,mul_comm]
  let f := Units.map high.toMonoidHom
  let g := Units.map embed.toMonoidHom
  have k : f x = g (basis^i) := Units.ext q
  change (f (x^m)).val = (g (basis^(i*m))).val
  rw [map_zpow,k,zpow_mul,← map_zpow g]

theorem Reading.kill (r : Reading a i) (h : a^2 = 1) : (13:ℤ)^19 ∣ i := by
  apply (character_zero i).mp
  have k : a^168 = 1 := by rw [show 168=2*84 from rfl,pow_mul,h,one_pow]
  rw [Reading,k] at r
  exact r.unique Digit.one
end

section
/-! The five checks on conjugate products use only the original 20-digit input accuracy. -/
theorem product_digit (i j : Fin 9) (x : Base)
    (u : embed x * (residueAt i * residueAt j) = 4) :
    Digit (nodeWeight i * nodeWeight j) (embed x) := by
  rw [nodeWeight,nodeWeight,div_mul_div_comm,show (2:Fld)*2=4 by norm_num]
  have p : Digit 4 4 := by simpa using Digit.nat 4 (by decide)
  exact p.div ((local_prod i).mul (local_prod j)) u

theorem readw : Reading EPI.Elliptic.w 1067520295894017766957 := by
  change Reading _ ((1067520295894017766957:ℕ):ℤ)
  apply Reading.start (x:=(4127729643472177390293:Base))
  · have p : Digit 8 8 := by simpa using Digit.nat 8 (by decide)
    exact (point_digit 0).div p (by decide +kernel)
  exact (by decide +kernel :
    (4127729643472177390293:Base)^168 = (2019541981652074319142:Base)^(1067520295894017766957:ℕ))

theorem read76 : Reading (nodeWeight 7 * nodeWeight 6) 1057456346468905999818 := by
  change Reading _ ((1057456346468905999818:ℕ):ℤ)
  apply Reading.start (x:=(2852871426832551488582:Base))
  · exact product_digit _ _ _ (by decide +kernel)
  exact (by decide +kernel :
    (2852871426832551488582:Base)^168 = (2019541981652074319142:Base)^(1057456346468905999818:ℕ))

theorem read21 : Reading (nodeWeight 2 * nodeWeight 1) 1334515303020995388674 := by
  change Reading _ ((1334515303020995388674:ℕ):ℤ)
  apply Reading.start (x:=(3688944155120980703302:Base))
  · exact product_digit _ _ _ (by decide +kernel)
  exact (by decide +kernel :
    (3688944155120980703302:Base)^168 = (2019541981652074319142:Base)^(1334515303020995388674:ℕ))

theorem read03 : Reading (nodeWeight 0 * nodeWeight 3) 1083406153992332640568 := by
  change Reading _ ((1083406153992332640568:ℕ):ℤ)
  apply Reading.start (x:=(5886192728565011926877:Base))
  · exact product_digit _ _ _ (by decide +kernel)
  exact (by decide +kernel :
    (5886192728565011926877:Base)^168 = (2019541981652074319142:Base)^(1083406153992332640568:ℕ))

theorem read54 : Reading (nodeWeight 5 * nodeWeight 4) 1237814622688579645982 := by
  change Reading _ ((1237814622688579645982:ℕ):ℤ)
  apply Reading.start (x:=(12157558229663776943360:Base))
  · exact product_digit _ _ _ (by decide +kernel)
  exact (by decide +kernel :
    (12157558229663776943360:Base)^168 = (2019541981652074319142:Base)^(1237814622688579645982:ℕ))
end

end
end EPI.Elliptic.FiniteMark
