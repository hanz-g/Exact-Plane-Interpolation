import BiranIINativeThreeReesLaurentFraction
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.BasicOpen

/-! Comparison of the actual degree-zero twisting sheaf on the literal
three-coordinate Rees Proj with its nonnegative-total-degree Laurent
coefficients. No abstract replacement chart and no cohomology assumption. -/
namespace BiranII.NativeThreeReesLaurentSections
open AlgebraicGeometry CategoryTheory Opposite MvPolynomial
open BiranII.NativeThreeReesLaurentFraction
open BiranII.PlaneLaurentFractionCode BiranII.PlaneLaurentHomogeneousFraction
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]

abbrev Xr := Proj (grade k)
abbrev O := Proj.twistingSheaf (grade k) 0

def denominator (m : Fin 3 →₀ ℕ) : reesAlgebra (origin k) :=
  (gradeOfCoeff k (monomial m (1 : k))
    ((MvPolynomial.monomial_mem_pow_idealOfVars_iff m.degree m one_ne_zero).mpr le_rfl)).val

theorem denominator_grade (m : Fin 3 →₀ ℕ) : denominator k m ∈ grade k m.degree :=
  (gradeOfCoeff k (monomial m (1 : k))
    ((MvPolynomial.monomial_mem_pow_idealOfVars_iff m.degree m one_ne_zero).mpr le_rfl)).property

theorem denominator_coe (m : Fin 3 →₀ ℕ) :
    (denominator k m : Polynomial (base k)) = Polynomial.monomial m.degree (monomial m 1) :=
  rfl

theorem denominator_ne_zero (m : Fin 3 →₀ ℕ) : denominator k m ≠ 0 := by
  intro h
  have h' := congrArg Subtype.val h
  change Polynomial.monomial m.degree (monomial m (1 : k)) = 0 at h'
  exact one_ne_zero (MvPolynomial.monomial_eq_zero.mp
    ((Polynomial.monomial_eq_zero_iff _ _).mp h'))

theorem denominator_pow_coe (m : Fin 3 →₀ ℕ) (N : ℕ) :
    ((denominator k m)^N : reesAlgebra (origin k)).val =
      Polynomial.monomial (N*m.degree) (monomial (N • m) 1) := by
  change (Polynomial.monomial m.degree (monomial m (1 : k)))^N = _
  rw [Polynomial.monomial_pow,MvPolynomial.monomial_pow,one_pow,mul_comm m.degree N]

theorem denominator_mul (m n : Fin 3 →₀ ℕ) :
    denominator k m * denominator k n = denominator k (m+n) := by
  apply Subtype.ext
  change Polynomial.monomial m.degree (monomial m (1 : k)) *
    Polynomial.monomial n.degree (monomial n 1) =
    Polynomial.monomial (m+n).degree (monomial (m+n) 1)
  rw [Polynomial.monomial_mul_monomial,MvPolynomial.monomial_mul_monomial,one_mul,map_add]

abbrev U (m : Fin 3 →₀ ℕ) : (Xr k).Opens := Proj.basicOpen (grade k) (denominator k m)

theorem open_add (m n : Fin 3 →₀ ℕ) : U k (m+n) = U k m ⊓ U k n := by
  change Proj.basicOpen (grade k) (denominator k (m+n)) = _
  rw [← denominator_mul]
  exact Proj.basicOpen_mul (grade k) _ _

theorem denominator_pow_grade (m : Fin 3 →₀ ℕ) (N : ℕ) :
    denominator k m ^ N ∈ grade k (N*m.degree) := by
  simpa only [Nat.nsmul_eq_mul] using SetLike.pow_mem_graded N (denominator_grade k m)

theorem open_le_power (m : Fin 3 →₀ ℕ) (N : ℕ) :
    U k m ≤ Proj.basicOpen (grade k) (denominator k m ^ N) :=
  fun x hx hp => hx (x.isPrime.mem_of_pow_mem N hp)

def fraction (m : Fin 3 →₀ ℕ) (N : ℕ) (a : grade k (N*m.degree)) :
    Γ(O k,U k m) :=
  Proj.twistingSheaf.const (by simp) a.val (denominator k m ^ N) a.property
    (denominator_pow_grade k m N) (U k m) (open_le_power k m N)

theorem actual_section_exists_fraction (m : Fin 3 →₀ ℕ) (hm : 0 < m.degree)
    (s : Γ(O k,U k m)) :
    ∃ (N : ℕ) (a : grade k (N*m.degree)), s = fraction k m N a := by
  obtain ⟨N,n,hn,r,hr,he⟩ := Proj.twistingSheaf.exists_eq_const_basicOpen
    (denominator_grade k m) hm s
  have hn' : n = N*m.degree := by omega
  subst n
  exact ⟨N,⟨r,hr⟩,he⟩

private theorem numerator_coe {n : ℕ} (a : grade k n) :
    a.val.val = Polynomial.monomial n (gradeCoeff k a) :=
  (reesAlgebra.mem_grade_iff_monomial_coeff.mp a.property).symm

theorem fraction_code_eq_iff_rees_cross
    (m n : Fin 3 →₀ ℕ) (M N : ℕ)
    (a : grade k (M*m.degree)) (b : grade k (N*n.degree)) :
    fractionCode k m M a = fractionCode k n N b ↔
      denominator k n ^ N * a.val = denominator k m ^ M * b.val := by
  let P := monomial (N • n) (1 : k) * gradeCoeff k a
  let Q := monomial (M • m) (1 : k) * gradeCoeff k b
  have hcode : fractionCode k m M a = fractionCode k n N b ↔ P = Q :=
    plane_laurent_fraction_eq_iff_coeff_cross (M • m) (N • n)
      (gradeCoeff k a) (gradeCoeff k b)
  have hL : (denominator k n ^ N * a.val).val =
      Polynomial.monomial (N*n.degree + M*m.degree) P := by
    change ((denominator k n ^ N).val * a.val.val) = _
    rw [denominator_pow_coe,numerator_coe,Polynomial.monomial_mul_monomial]
  have hR : (denominator k m ^ M * b.val).val =
      Polynomial.monomial (N*n.degree + M*m.degree) Q := by
    change ((denominator k m ^ M).val * b.val.val) = _
    rw [denominator_pow_coe,numerator_coe,Polynomial.monomial_mul_monomial,
      add_comm (M*m.degree) (N*n.degree)]
  refine hcode.trans ⟨?_,?_⟩
  · intro h
    apply Subtype.ext
    exact hL.trans ((congrArg (Polynomial.monomial _) h).trans hR.symm)
  · intro h
    have he := hL.symm.trans ((congrArg Subtype.val h).trans hR)
    have h' := congrArg (fun t : Polynomial (base k) => t.coeff (N*n.degree + M*m.degree)) he
    simpa only [Polynomial.coeff_monomial_same] using h'

def res {V W : (Xr k).Opens} (h : V ≤ W) (s : Γ(O k,W)) : Γ(O k,V) :=
  (O k).presheaf.map (homOfLE h).op s

theorem actual_restricted_fraction_eq_iff_code
    (w m n : Fin 3 →₀ ℕ) (hw : 0 < w.degree)
    (h₁ : U k w ≤ U k m) (h₂ : U k w ≤ U k n)
    (M N : ℕ) (a : grade k (M*m.degree)) (b : grade k (N*n.degree)) :
    res k h₁ (fraction k m M a) = res k h₂ (fraction k n N b) ↔
      fractionCode k m M a = fractionCode k n N b := by
  have hi := HomogeneousIdeal.mem_irrelevant_of_mem (grade k) hw (denominator_grade k w)
  rw [res,res,fraction,fraction,Proj.twistingSheaf.res_const,
    Proj.twistingSheaf.res_const,Proj.twistingSheaf.const_eq_const_iff hi]
  rw [fraction_code_eq_iff_rees_cross]
  constructor
  · rintro ⟨r,hr⟩
    exact sub_eq_zero.mp (((IsRegular.of_ne_zero (denominator_ne_zero k w)).pow r).left.mul_left_eq_zero_iff.mp hr)
  · intro h
    exact ⟨0,by rw [pow_zero,one_mul,h,sub_self]⟩

structure FractionPresentation (m : Fin 3 →₀ ℕ) (s : Γ(O k,U k m)) where
  N : ℕ
  a : grade k (N*m.degree)
  eq_repr : s = fraction k m N a

def chosenFraction (m : Fin 3 →₀ ℕ) (hm : 0 < m.degree) (s : Γ(O k,U k m)) :
    FractionPresentation k m s := Classical.choice (by
  obtain ⟨N,a,he⟩ := actual_section_exists_fraction k m hm s
  exact ⟨⟨N,a,he⟩⟩)

def sectionCode (m : Fin 3 →₀ ℕ) (hm : 0 < m.degree) (s : Γ(O k,U k m)) :
    (Fin 3 → ℤ) →₀ k :=
  let z := chosenFraction k m hm s
  fractionCode k m z.N z.a

private theorem res_id (m : Fin 3 →₀ ℕ) (s : Γ(O k,U k m)) :
    res k (le_rfl : U k m ≤ U k m) s = s := by
  have h : (homOfLE (le_rfl : U k m ≤ U k m)).op = 𝟙 (op (U k m)) := Subsingleton.elim _ _
  exact (congrArg (fun f : op (U k m) ⟶ op (U k m) => (O k).presheaf.map f s) h).trans
    (ConcreteCategory.congr_hom ((O k).presheaf.map_id (op (U k m))) s)

theorem actual_section_code_any_fraction (m : Fin 3 →₀ ℕ) (hm : 0 < m.degree)
    (s : Γ(O k,U k m)) (N : ℕ) (a : grade k (N*m.degree))
    (hs : s = fraction k m N a) :
    sectionCode k m hm s = fractionCode k m N a := by
  let p := chosenFraction k m hm s
  exact (actual_restricted_fraction_eq_iff_code k m m m hm le_rfl le_rfl p.N N p.a a).mp
    ((res_id k m _).trans (p.eq_repr.symm.trans (hs.trans (res_id k m _).symm)))

theorem actual_section_code_injective (m : Fin 3 →₀ ℕ) (hm : 0 < m.degree) :
    Function.Injective (sectionCode k m hm) := by
  intro s t h
  let p := chosenFraction k m hm s
  let q := chosenFraction k m hm t
  have he := (actual_restricted_fraction_eq_iff_code k m m m hm le_rfl le_rfl p.N q.N p.a q.a).mpr h
  exact p.eq_repr.trans ((res_id k m _).symm.trans (he.trans ((res_id k m _).trans q.eq_repr.symm)))

theorem actual_section_code_restriction (m n : Fin 3 →₀ ℕ)
    (hm : 0 < m.degree) (hn : 0 < n.degree) (h : U k n ≤ U k m)
    (s : Γ(O k,U k m)) :
    sectionCode k n hn (res k h s) = sectionCode k m hm s := by
  let p := chosenFraction k m hm s
  let t := res k h s
  let q := chosenFraction k n hn t
  exact (actual_restricted_fraction_eq_iff_code k n n m hn le_rfl h q.N p.N q.a p.a).mp
    ((res_id k n _).trans (q.eq_repr.symm.trans (congrArg (res k h) p.eq_repr)))

theorem actual_section_code_support (m : Fin 3 →₀ ℕ) (hm : 0 < m.degree)
    (s : Γ(O k,U k m)) :
    (∀ e ∈ (sectionCode k m hm s).support, 0 ≤ planeSignedDegree e) ∧
    (∀ e ∈ (sectionCode k m hm s).support, ∀ i : Fin 3, m i = 0 → 0 ≤ e i) :=
  actual_rees_fraction_code_support k m (chosenFraction k m hm s).N
    (chosenFraction k m hm s).a

theorem actual_laurent_code_lifts_to_section (m : Fin 3 →₀ ℕ) (hm : 0 < m.degree)
    (F : (Fin 3 → ℤ) →₀ k) (hD : ∀ e ∈ F.support, 0 ≤ planeSignedDegree e)
    (hF : ∀ e ∈ F.support, ∀ i : Fin 3, m i = 0 → 0 ≤ e i) :
    ∃ s : Γ(O k,U k m), sectionCode k m hm s = F := by
  obtain ⟨N,a,ha⟩ := actual_rees_laurent_code_lifts_to_grade_fraction k m F hD hF
  exact ⟨fraction k m N a,(actual_section_code_any_fraction k m hm _ N a rfl).trans ha⟩

private theorem coeff_fraction_sub {m : Fin 3 →₀ ℕ} {P Q : ℕ}
    (a : grade k (P*m.degree)) (b : grade k (Q*m.degree)) :
    ∀ (F : grade k ((P+Q)*m.degree)),
      F.val = denominator k m ^ Q * a.val - denominator k m ^ P * b.val →
      gradeCoeff k F = monomial (Q • m) (1 : k) * gradeCoeff k a -
        monomial (P • m) 1 * gradeCoeff k b := by
  intro F hF
  change F.val.val.coeff ((P+Q)*m.degree) = _
  rw [hF]
  change (((denominator k m ^ Q).val * a.val.val) -
    ((denominator k m ^ P).val * b.val.val)).coeff ((P+Q)*m.degree) = _
  rw [denominator_pow_coe,denominator_pow_coe,numerator_coe,numerator_coe,
    Polynomial.monomial_mul_monomial,Polynomial.monomial_mul_monomial,Polynomial.coeff_sub,
    Nat.add_mul,add_comm (Q*m.degree) (P*m.degree)]
  simp only [Polynomial.coeff_monomial_same]

private theorem code_sub (m : Fin 3 →₀ ℕ) (P Q : base k) :
    planeFractionLaurent m (P-Q) = planeFractionLaurent m P - planeFractionLaurent m Q :=
  map_sub (Finsupp.embDomain.addMonoidHom (planeFractionExponent m))
    (AddMonoidAlgebra.coeff P) (AddMonoidAlgebra.coeff Q)

theorem actual_section_code_sub (m : Fin 3 →₀ ℕ) (hm : 0 < m.degree)
    (s t : Γ(O k,U k m)) :
    sectionCode k m hm (s-t) = sectionCode k m hm s - sectionCode k m hm t := by
  let p := chosenFraction k m hm s
  let q := chosenFraction k m hm t
  have hp : denominator k m ^ q.N * p.a.val ∈ grade k ((p.N+q.N)*m.degree) := by
    rw [Nat.add_mul,add_comm]
    exact SetLike.mul_mem_graded (denominator_pow_grade k m q.N) p.a.property
  have hq : denominator k m ^ p.N * q.a.val ∈ grade k ((p.N+q.N)*m.degree) := by
    rw [Nat.add_mul]
    exact SetLike.mul_mem_graded (denominator_pow_grade k m p.N) q.a.property
  let F : grade k ((p.N+q.N)*m.degree) := ⟨_,sub_mem hp hq⟩
  have hForm : s-t = fraction k m (p.N+q.N) F := by
    have hsub := Proj.twistingSheaf.const_sub_const
      (n := (0 : ℤ)) (by simp : ((p.N*m.degree : ℕ) : ℤ) = ((p.N*m.degree : ℕ) : ℤ) + 0)
      (by simp : ((q.N*m.degree : ℕ) : ℤ) = ((q.N*m.degree : ℕ) : ℤ) + 0)
      p.a.property (denominator_pow_grade k m p.N)
      q.a.property (denominator_pow_grade k m q.N)
      (open_le_power k m p.N) (open_le_power k m q.N)
    calc
      s-t = fraction k m p.N p.a - fraction k m q.N q.a :=
        congrArg₂ (· - ·) p.eq_repr q.eq_repr
      _ = _ := hsub.trans (Proj.twistingSheaf.const_ext (by
        change denominator k m ^ (p.N+q.N) * F.val =
          (denominator k m ^ p.N * denominator k m ^ q.N) * F.val
        rw [pow_add]))
  have hc := actual_section_code_any_fraction k m hm (s-t) (p.N+q.N) F hForm
  calc
    sectionCode k m hm (s-t) = fractionCode k m (p.N+q.N) F := hc
    _ = sectionCode k m hm s - sectionCode k m hm t := by
      change planeFractionLaurent ((p.N+q.N) • m) (gradeCoeff k F) =
        planeFractionLaurent (p.N • m) (gradeCoeff k p.a) -
          planeFractionLaurent (q.N • m) (gradeCoeff k q.a)
      rw [coeff_fraction_sub k (m := m) (P := p.N) (Q := q.N) p.a q.a F rfl,add_nsmul, code_sub]
      rw [plane_fraction_laurent_raise_both]
      rw [add_comm (p.N • m) (q.N • m),plane_fraction_laurent_raise_both]

end
end BiranII.NativeThreeReesLaurentSections
