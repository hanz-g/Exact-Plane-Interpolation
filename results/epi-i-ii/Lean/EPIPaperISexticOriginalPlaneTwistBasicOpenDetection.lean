import EPIPaperISexticOriginalPlaneNegativeTwist

/-! A local, domain-based continuation lemma for sections on the true
original plane. Needed because the original blow-up is an isomorphism
onto the punctured plane, not the entire projective plane. -/
noncomputable section

namespace EPIPaperISexticProj
open AlgebraicGeometry CategoryTheory
universe u
variable (K : Type u) [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra

/-- A section on any open of the original plane vanishes if its
restriction to a contained nonzero homogeneous standard open vanishes.
Local numerators are tested on intersections; no extension or Hartogs
hypothesis, and no assertion that the tested open covers the first one. -/
theorem originalPlaneTwist_zero_of_basicOpen_restriction
    (n : ℤ) {U : (Proj (planeGrade K)).Opens}
    {f : SexticPlanePoly K} {d : ℕ} (hf : f ∈ planeGrade K d) (hd : 0 < d) (hf₀ : f ≠ 0)
    (iFU : Proj.basicOpen (planeGrade K) f ⟶ U)
    (s : Γ(Proj.twistingSheaf (planeGrade K) n, U))
    (hs : (Proj.twistingSheaf (planeGrade K) n).presheaf.map iFU.op s = 0) : s = 0 := by
  let T := Proj.twistingSheaf (planeGrade K) n
  apply Proj.twistingSheaf.ext
  intro x
  obtain ⟨a,b,hab,r,g,hr,hg,iGU,ha,hxg,hlocal⟩ :=
    Proj.twistingSheaf.locally_const_basicOpen (𝒜 := planeGrade K) (n := n) s x.1 x.2
  let F := Proj.basicOpen (planeGrade K) f
  let G := Proj.basicOpen (planeGrade K) g
  let W := Proj.basicOpen (planeGrade K) (f*g)
  have hWF : W ≤ F := (Proj.basicOpen_mul (planeGrade K) f g).le.trans inf_le_left
  have hWG : W ≤ G := (Proj.basicOpen_mul (planeGrade K) f g).le.trans inf_le_right
  let jF : W ⟶ F := homOfLE hWF
  let jG : W ⟶ G := homOfLE hWG
  have hg₀ : g ≠ 0 := by
    intro h
    have hn : g ∉ x.1.asHomogeneousIdeal := hxg
    exact hn (h.symm ▸ zero_mem _)
  have hzero : T.presheaf.map jF.op (0 : Γ(T, F)) = (0 : Γ(T, W)) :=
    Proj.twistingSheaf.ext (fun _ => rfl)
  have hFzero : T.presheaf.map jF.op (T.presheaf.map iFU.op s) = 0 :=
    (congrArg (fun v : Γ(T, F) => T.presheaf.map jF.op v) hs).trans hzero
  have hsame : T.presheaf.map jF.op (T.presheaf.map iFU.op s) =
      T.presheaf.map jG.op (T.presheaf.map iGU.op s) :=
    Proj.twistingSheaf.ext (fun _ => rfl)
  have hGzero : T.presheaf.map jG.op (T.presheaf.map iGU.op s) = 0 :=
    hsame.symm.trans hFzero
  have hconst : Proj.twistingSheaf.const (𝒜 := planeGrade K) (n := n)
      hab r g hr hg W hWG = 0 := by
    have he : T.presheaf.map jG.op (T.presheaf.map iGU.op s) =
        Proj.twistingSheaf.const (𝒜 := planeGrade K) (n := n) hab r g hr hg W hWG :=
      (congrArg (fun v : Γ(T, G) => T.presheaf.map jG.op v) hlocal).trans
        (Proj.twistingSheaf.res_const (𝒜 := planeGrade K) (n := n)
          hab r g hr hg le_rfl jG)
    exact he.symm.trans hGzero
  have hfg : f*g ∈ HomogeneousIdeal.irrelevant (planeGrade K) :=
    HomogeneousIdeal.mem_irrelevant_of_mem (planeGrade K) (show 0 < d+a by omega)
      (SetLike.mul_mem_graded hf hg)
  obtain ⟨N, hN⟩ := (Proj.twistingSheaf.const_eq_zero_iff
    (𝒜 := planeGrade K) (n := n) hfg hab hr hg hWG).mp hconst
  have hr₀ : r = 0 := (mul_eq_zero.mp hN).resolve_left (pow_ne_zero N (mul_ne_zero hf₀ hg₀))
  subst r
  let y : G := ⟨x.1, hxg⟩
  have hlocal₀ : T.presheaf.map iGU.op s = 0 :=
    hlocal.trans (Proj.twistingSheaf.const_zero (𝒜 := planeGrade K) (n := n) hab g hr hg le_rfl)
  have hvalue : (T.presheaf.map iGU.op s).val y = (0 : Γ(T, G)).val y :=
    congrArg (fun v : Γ(T, G) => v.val y) hlocal₀
  have hre : (T.presheaf.map iGU.op s).val y = s.val x :=
    Proj.twistingSheaf.res_apply (𝒜 := planeGrade K) (n := n) iGU s y
  have hy : (0 : Γ(T, G)).val y = 0 :=
    Proj.twistingSheaf.zero_apply (𝒜 := planeGrade K) (n := n) y
  have hx : (0 : Γ(T, U)).val x = 0 :=
    Proj.twistingSheaf.zero_apply (𝒜 := planeGrade K) (n := n) x
  exact hre.symm.trans (hvalue.trans (hy.trans hx.symm))

end EPIPaperISexticProj
