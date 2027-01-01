import EPIPaperISexticOriginalBinaryProjRatFuncChart

/-! The original two polynomial charts have the same coefficient map
into the original generic stalk. Their arbitrary polynomial/fraction reads
are eval₂ with that same map and the actual corresponding parameter. -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite HomogeneousLocalization
open scoped AlgebraicGeometry Polynomial

namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]

private abbrev P := Proj (grade K)
private abbrev X₀ : Poly K := MvPolynomial.X (0 : Fin 2)
private abbrev X₁ : Poly K := MvPolynomial.X (1 : Fin 2)
private abbrev W := Proj.basicOpen (grade K) (X₀ K * X₁ K)

private theorem originalBinaryProjVariable_deg (j : Fin 2) :
    MvPolynomial.X j ∈ grade K 1 :=
  (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X K j)

private theorem originalBinaryProjCommon_hasGeneric :
    genericPoint (P K) ∈ W K := by
  have e : W K = originalBinaryProjParameterOpen K 0 ⊓ originalBinaryProjParameterOpen K 1 :=
    Proj.basicOpen_mul (grade K) (X₀ K) (X₁ K)
  exact (congrArg (fun V : (P K).Opens => genericPoint (P K) ∈ V) e).mpr
    ⟨originalBinaryProjParameter_hasGeneric K 0, originalBinaryProjParameter_hasGeneric K 1⟩

def originalBinaryProjCommonCoefficient :
    K →+* (P K).functionField :=
  ((P K).presheaf.germ (W K) (genericPoint (P K))
    (originalBinaryProjCommon_hasGeneric K)).hom.comp
      ((Proj.awayToSection (grade K) (X₀ K * X₁ K)).hom.comp
        (algebraMap K (Away (grade K) (X₀ K * X₁ K))))

set_option backward.isDefEq.respectTransparency false in
private theorem originalBinaryProjCoefficient_read_of_factor
    (i : Fin 2) {d : ℕ} {z : Poly K} (hd : z ∈ grade K d)
    (he : X₀ K * X₁ K = MvPolynomial.X i * z) (a : K) :
    originalBinaryProjRatFuncEquiv K i (algebraMap K[X] (RatFunc K) (Polynomial.C a)) =
      originalBinaryProjCommonCoefficient K a := by
  let X := P K
  let U := originalBinaryProjParameterOpen K i
  let η := genericPoint X
  let h : W K ≤ U := Proj.basicOpen_mono _ _ _ ⟨z, he⟩
  let w := X.presheaf.germ (W K) η (originalBinaryProjCommon_hasGeneric K)
  let r := Proj.awayToSection (grade K) (X₀ K * X₁ K)
  let s := Proj.awayToSection (grade K) (MvPolynomial.X i)
  let θ := awayMap (grade K) hd he
  let b := algebraMap K (Std K (Fin 2) i) a
  let b' := algebraMap K (Away (grade K) (X₀ K * X₁ K)) a
  have hpar : literalOriginalSourceStandardRingIso K i (Polynomial.C a) = b :=
    (literalOriginalSourceStandardRingIso K i).commutes a
  have hmap : θ b = b' :=
    HomogeneousLocalization.awayMap_fromZeroRingHom (grade K) hd he (algebraMap K (grade K 0) a)
  have hres : CommRingCat.ofHom θ ≫ r = s ≫ X.presheaf.map (homOfLE h).op :=
    Proj.awayMap_awayToSection (grade K) hd he
  have ha : r (θ b) = X.presheaf.map (homOfLE h).op (s b) :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hres) b
  have hread :
      X.presheaf.germ U η (originalBinaryProjParameter_hasGeneric K i) (s b) = w (r (θ b)) :=
    (TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE h) η
      (originalBinaryProjCommon_hasGeneric K) (s b)).symm.trans
        ((congrArg (fun v => w v) ha).symm)
  calc
    _ = X.presheaf.germ U η (originalBinaryProjParameter_hasGeneric K i)
        (s (literalOriginalSourceStandardRingIso K i (Polynomial.C a))) :=
      originalBinaryProjRatFuncEquiv_polynomial K i (Polynomial.C a)
    _ = X.presheaf.germ U η (originalBinaryProjParameter_hasGeneric K i) (s b) :=
      congrArg (fun v => X.presheaf.germ U η (originalBinaryProjParameter_hasGeneric K i) (s v)) hpar
    _ = w (r (θ b)) := hread
    _ = w (r b') := congrArg (fun v => w (r v)) hmap
    _ = _ := rfl

theorem originalBinaryProjRatFuncEquiv_coeff (i : Fin 2) (a : K) :
    originalBinaryProjRatFuncEquiv K i (algebraMap K[X] (RatFunc K) (Polynomial.C a)) =
      originalBinaryProjCommonCoefficient K a := by
  rcases ((show ∀ j : Fin 2, j = 0 ∨ j = 1 from by decide) i) with rfl | rfl
  · exact originalBinaryProjCoefficient_read_of_factor K 0
      (originalBinaryProjVariable_deg K 1) rfl a
  · exact originalBinaryProjCoefficient_read_of_factor K 1
      (originalBinaryProjVariable_deg K 0) (mul_comm (X₀ K) (X₁ K)) a

theorem originalBinaryProjRatFuncEquiv_eval₂ (i : Fin 2) (p : K[X]) :
    originalBinaryProjRatFuncEquiv K i (algebraMap K[X] (RatFunc K) p) =
      p.eval₂ (originalBinaryProjCommonCoefficient K)
        (originalBinaryProjRatFuncEquiv K i (algebraMap K[X] (RatFunc K) Polynomial.X)) := by
  let f := (originalBinaryProjRatFuncEquiv K i).toRingHom.comp (algebraMap K[X] (RatFunc K))
  let s := originalBinaryProjCommonCoefficient K
  let g := Polynomial.eval₂RingHom s (f Polynomial.X)
  have hC (a : K) : f (Polynomial.C a) = g (Polynomial.C a) := by
    change f (Polynomial.C a) = (Polynomial.C a).eval₂ s (f Polynomial.X)
    exact (originalBinaryProjRatFuncEquiv_coeff K i a).trans
      (Polynomial.eval₂_C (a := a) s (f Polynomial.X)).symm
  have hX : f Polynomial.X = g Polynomial.X := by
    change f Polynomial.X = Polynomial.X.eval₂ s (f Polynomial.X)
    exact (Polynomial.eval₂_X s (f Polynomial.X)).symm
  have he : f = g := Polynomial.ringHom_ext' (RingHom.ext hC) hX
  exact DFunLike.congr_fun he p

end EPIPaperISexticProj
