import EPIPaperISexticOriginalPlanePunctureProducts
import EPIPaperISexticOriginalPlaneTwistBasicOpenDetection

/-! Negative twists on the original plane on any open containing both
explicit test opens for a finite marked roster. The actual E₀ center open
is a separate scheme-theoretic consumer of this theorem. -/
noncomputable section
namespace EPIPaperISexticProj
open AlgebraicGeometry CategoryTheory
universe u v
variable (K : Type u) [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra

/-- If the two original-plane test opens determined by the two coordinate
arrays are contained in U, every negative-twist section on U is zero.
The common intersection suffices; the two opens are not required to cover U. -/
theorem originalPlanePunctured_negative_zero {ι : Type v} [Fintype ι] [Nonempty ι]
    (a b : ι → K) (n : ℤ) (hn : n < 0) {U : (Proj (planeGrade K)).Opens}
    (hFU : Proj.basicOpen (planeGrade K) (originalPlanePunctureProduct K 1 a) ≤ U)
    (hGU : Proj.basicOpen (planeGrade K) (originalPlanePunctureProduct K 2 b) ≤ U)
    (s : Γ(Proj.twistingSheaf (planeGrade K) n, U)) : s = 0 := by
  let f : SexticPlanePoly K := originalPlanePunctureProduct K 1 a
  let g : SexticPlanePoly K := originalPlanePunctureProduct K 2 b
  let d : ℕ := Fintype.card ι
  let T := Proj.twistingSheaf (planeGrade K) n
  let F := Proj.basicOpen (planeGrade K) f
  let G := Proj.basicOpen (planeGrade K) g
  let V := Proj.basicOpen (planeGrade K) (f*g)
  let iF : F ⟶ U := homOfLE hFU
  let iG : G ⟶ U := homOfLE hGU
  let zF : Γ(T,F) := T.presheaf.map iF.op s
  let zG : Γ(T,G) := T.presheaf.map iG.op s
  have hf : f ∈ planeGrade K d := originalPlanePunctureProduct_homogeneous K 1 a
  have hg : g ∈ planeGrade K d := originalPlanePunctureProduct_homogeneous K 2 b
  have hd : 0 < d := Fintype.card_pos
  have hf₀ : f ≠ 0 := originalPlanePunctureProduct_nonzero K 1 (by decide) a
  have hg₀ : g ≠ 0 := originalPlanePunctureProduct_nonzero K 2 (by decide) b
  obtain ⟨k, e, he, p, hp, hF⟩ := Proj.twistingSheaf.exists_eq_const_basicOpen
    (𝒜 := planeGrade K) (n := n) hf hd zF
  obtain ⟨l, e', he', q, hq, hG⟩ := Proj.twistingSheaf.exists_eq_const_basicOpen
    (𝒜 := planeGrade K) (n := n) hg hd zG
  have hpf : f^k ∈ planeGrade K (k*d) := by
    simpa only [Nat.nsmul_eq_mul] using SetLike.pow_mem_graded k hf
  have hpg : g^l ∈ planeGrade K (l*d) := by
    simpa only [Nat.nsmul_eq_mul] using SetLike.pow_mem_graded l hg
  have hdenF : F ≤ Proj.basicOpen (planeGrade K) (f^k) :=
    fun x hx hfk => hx (x.isPrime.mem_of_pow_mem k hfk)
  have hdenG : G ≤ Proj.basicOpen (planeGrade K) (g^l) :=
    fun x hx hgl => hx (x.isPrime.mem_of_pow_mem l hgl)
  have hV : V ≤ F ⊓ G := (Proj.basicOpen_mul (planeGrade K) f g).le
  have hVF : V ≤ F := hV.trans inf_le_left
  have hVG : V ≤ G := hV.trans inf_le_right
  let jF : V ⟶ F := homOfLE hVF
  let jG : V ⟶ G := homOfLE hVG
  let cF : Γ(T,V) := Proj.twistingSheaf.const (𝒜 := planeGrade K) (n := n)
    he p (f^k) hp hpf V (hVF.trans hdenF)
  let cG : Γ(T,V) := Proj.twistingSheaf.const (𝒜 := planeGrade K) (n := n)
    he' q (g^l) hq hpg V (hVG.trans hdenG)
  have hrestrictF : T.presheaf.map jF.op zF = cF :=
    (congrArg (fun z : Γ(T,F) => T.presheaf.map jF.op z) hF).trans
      (Proj.twistingSheaf.res_const (𝒜 := planeGrade K) (n := n) he p (f^k) hp hpf hdenF jF)
  have hrestrictG : T.presheaf.map jG.op zG = cG :=
    (congrArg (fun z : Γ(T,G) => T.presheaf.map jG.op z) hG).trans
      (Proj.twistingSheaf.res_const (𝒜 := planeGrade K) (n := n) he' q (g^l) hq hpg hdenG jG)
  have hsame : T.presheaf.map jF.op zF = T.presheaf.map jG.op zG :=
    Proj.twistingSheaf.ext (fun _ => rfl)
  have hc : cF = cG := hrestrictF.symm.trans (hsame.trans hrestrictG)
  have hi : f*g ∈ HomogeneousIdeal.irrelevant (planeGrade K) :=
    HomogeneousIdeal.mem_irrelevant_of_mem (planeGrade K) (show 0 < d+d by omega)
      (SetLike.mul_mem_graded hf hg)
  obtain ⟨N,hN⟩ := (Proj.twistingSheaf.const_eq_const_iff (𝒜 := planeGrade K) (n := n)
    hi he he' hp hpf hq hpg (hVF.trans hdenF) (hVG.trans hdenG)).mp hc
  have hcross : g^l*p = f^k*q :=
    sub_eq_zero.mp ((mul_eq_zero.mp hN).resolve_left (pow_ne_zero N (mul_ne_zero hf₀ hg₀)))
  have hdeg : q.totalDegree < l*d := by
    have h₁ : q.IsHomogeneous e' := hq
    have h₂ := h₁.totalDegree_le
    omega
  have hp₀ : p = 0 := originalPlanePuncture_cross_zero K a b k l p q hdeg hcross
  subst p
  have hz : zF = 0 := hF.trans
    (Proj.twistingSheaf.const_zero (𝒜 := planeGrade K) (n := n) he (f^k) hp hpf hdenF)
  exact originalPlaneTwist_zero_of_basicOpen_restriction K n hf hd hf₀ iF s hz

end EPIPaperISexticProj
