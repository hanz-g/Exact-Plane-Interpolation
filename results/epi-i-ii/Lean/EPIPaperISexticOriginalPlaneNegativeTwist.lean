import EPIPaperISexticOriginalPlaneStandardCover
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.BasicOpen
import Mathlib.Algebra.MvPolynomial.Degrees

/-! Original §13.3 negative twist on the actual plane. Two different coordinates suffice to
force the numerator of a negative-degree global section to be zero. This is not pushforward from
X₀. -/
noncomputable section

namespace EPIPaperISexticProj
open AlgebraicGeometry CategoryTheory TopologicalSpace
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]

/-- On the true plane cover, the other-variable degree yields a
contradiction for a nonzero numerator of negative total twist. -/
theorem originalPlaneNegativeTwist_cross_mul (i j : Fin 3) (hij : i ≠ j)
    (k l : ℕ) (p q : SexticPlanePoly K) (hq : q.totalDegree < l)
    (he : (planeY K j)^l * p = (planeY K i)^k * q) : p = 0 := by
  by_contra hp
  have hcross : p * (MvPolynomial.X j)^l = q * (MvPolynomial.X i)^k :=
    (mul_comm _ _).trans (he.trans (mul_comm _ _))
  have h : (p * (MvPolynomial.X j)^l).degreeOf j = (q * (MvPolynomial.X i)^k).degreeOf j :=
    congrArg (fun f : SexticPlanePoly K => f.degreeOf j) hcross
  rw [MvPolynomial.degreeOf_mul_X_self_pow_eq_add_of_ne_zero j l hp,
    MvPolynomial.degreeOf_mul_X_pow_of_ne k hij.symm] at h
  have hh := MvPolynomial.degreeOf_le_totalDegree q j
  omega

/-- Vanishing of sections of the previously fixed `Proj (planeGrade K)`
with the indicated *negative* twist, compared on its actual opens. -/
theorem originalPlaneNegativeTwist_global_zero (n : ℤ) (hn : n < 0)
    (s : Γ(Proj.twistingSheaf (planeGrade K) n, ⊤)) : s = 0 := by
  classical
  let U := fun i : Fin 3 => Proj.basicOpen (planeGrade K) (planeY K i)
  let T := Proj.twistingSheaf (planeGrade K) n
  let z := fun i : Fin 3 => T.presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op s
  choose k d hd p hp hres using fun i : Fin 3 =>
    Proj.twistingSheaf.exists_eq_const_basicOpen (planeY_grade K i) Nat.zero_lt_one (z i)
  have hpow (i : Fin 3) : (planeY K i) ^ k i ∈ planeGrade K (k i * 1) := by
    simpa [mul_comm] using SetLike.pow_mem_graded (k i) (planeY_grade K i)
  have hden (i : Fin 3) : U i ≤ Proj.basicOpen (planeGrade K) ((planeY K i) ^ k i) :=
    fun x hx hk ↦ hx (x.isPrime.mem_of_pow_mem (k i) hk)
  let f (i : Fin 3) (W : (Proj (planeGrade K)).Opens) (l : W ≤ U i) : Γ(T, W) :=
    Proj.twistingSheaf.const (𝒜 := planeGrade K) (n := n) (hd i)
      (p i) ((planeY K i)^k i) (hp i) (hpow i) W (l.trans (hden i))
  have hf (i : Fin 3) : z i = f i (U i) le_rfl := hres i
  have hrestrict (i : Fin 3) (W : (Proj (planeGrade K)).Opens) (l : W ≤ U i) :
      T.presheaf.map (homOfLE l).op (f i (U i) le_rfl) = f i W l :=
    Proj.twistingSheaf.res_const (𝒜 := planeGrade K) (n := n) (hd i)
      (p i) ((planeY K i)^k i) (hp i) (hpow i) (le_rfl.trans (hden i)) (homOfLE l)
  have hz : ∀ i : Fin 3, p i = 0 := by
    intro i
    let j : Fin 3 := if i = 0 then 1 else 0
    have hij : i ≠ j := by
      by_cases hi : i = 0
      · have hj : j = 1 := ite_eq_left hi
        exact fun h => (show (0 : Fin 3) ≠ 1 by decide) (hi.symm.trans (h.trans hj))
      · have hj : j = 0 := ite_eq_right hi
        exact fun h => hi (h.trans hj)
    let g : SexticPlanePoly K := planeY K i * planeY K j
    let V := Proj.basicOpen (planeGrade K) g
    have hV : V ≤ U i ⊓ U j := (Proj.basicOpen_mul (planeGrade K) (planeY K i) (planeY K j)).le
    have hVi : V ≤ U i := hV.trans inf_le_left
    have hVj : V ≤ U j := hV.trans inf_le_right
    have hg : g ∈ HomogeneousIdeal.irrelevant (planeGrade K) :=
      HomogeneousIdeal.mem_irrelevant_of_mem (planeGrade K) (show 0 < (1+1 : ℕ) by decide)
        (SetLike.mul_mem_graded (planeY_grade K i) (planeY_grade K j))
    have hEq : T.presheaf.map (homOfLE hVi).op (z i) =
        T.presheaf.map (homOfLE hVj).op (z j) := by
      apply Proj.twistingSheaf.ext
      intro x
      rfl
    have hfi : T.presheaf.map (homOfLE hVi).op (z i) = f i V hVi :=
      (congrArg (fun w : Γ(T, U i) => T.presheaf.map (homOfLE hVi).op w)
        (hf i)).trans (hrestrict i V hVi)
    have hfj : T.presheaf.map (homOfLE hVj).op (z j) = f j V hVj :=
      (congrArg (fun w : Γ(T, U j) => T.presheaf.map (homOfLE hVj).op w)
        (hf j)).trans (hrestrict j V hVj)
    have hab : f i V hVi = f j V hVj := hfi.symm.trans (hEq.trans hfj)
    obtain ⟨N,hN⟩ := (Proj.twistingSheaf.const_eq_const_iff
      (𝒜 := planeGrade K) (n := n) hg (hd i) (hd j) (hp i) (hpow i) (hp j) (hpow j)
      (hVi.trans (hden i)) (hVj.trans (hden j))).mp hab
    have hgi : planeY K i ≠ 0 := MvPolynomial.X_ne_zero i
    have hgj : planeY K j ≠ 0 := MvPolynomial.X_ne_zero j
    have hmul : (planeY K j)^(k j) * p i = (planeY K i)^(k i) * p j :=
      sub_eq_zero.mp ((mul_eq_zero.mp hN).resolve_left (pow_ne_zero N (mul_ne_zero hgi hgj)))
    have hq : (p j).totalDegree < k j := by
      have hh : MvPolynomial.IsHomogeneous (p j) (d j) := hp j
      have hdeg := hh.totalDegree_le
      have hj := hd j
      simp only [Nat.mul_one] at hj
      omega
    exact originalPlaneNegativeTwist_cross_mul K i j hij (k i) (k j) (p i) (p j) hq hmul
  have hzero (i : Fin 3) : z i = 0 := by
    have hi : planeY K i ∈ HomogeneousIdeal.irrelevant (planeGrade K) :=
      HomogeneousIdeal.mem_irrelevant_of_mem (planeGrade K) Nat.zero_lt_one (planeY_grade K i)
    have hfi : f i (U i) le_rfl = 0 :=
      (Proj.twistingSheaf.const_eq_zero_iff (𝒜 := planeGrade K) (n := n) hi
        (hd i) (hp i) (hpow i) (le_rfl.trans (hden i))).mpr
        ⟨0, by rw [hz i, mul_zero]⟩
    exact (hf i).trans hfi
  apply Proj.twistingSheaf.ext
  intro x
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp ((literalSexticOriginalPlane_standardCover K).ge (Set.mem_univ x.1))
  let y : U i := ⟨x.1, hi⟩
  let l : U i ⟶ (⊤ : (Proj (planeGrade K)).Opens) := homOfLE le_top
  have hresValue : (z i).val y = s.val x :=
    Proj.twistingSheaf.res_apply (𝒜 := planeGrade K) (n := n) l s y
  have hValue : (z i).val y = (0 : Γ(T, U i)).val y :=
    congrArg (fun t : Γ(T, U i) => t.val y) (hzero i)
  have hy₀ : (0 : Γ(T, U i)).val y = 0 :=
    Proj.twistingSheaf.zero_apply (𝒜 := planeGrade K) (n := n) y
  have hx₀ : (0 : Γ(T, (⊤ : (Proj (planeGrade K)).Opens))).val x = 0 :=
    Proj.twistingSheaf.zero_apply (𝒜 := planeGrade K) (n := n) x
  exact hresValue.symm.trans (hValue.trans (hy₀.trans hx₀.symm))

end EPIPaperISexticProj
