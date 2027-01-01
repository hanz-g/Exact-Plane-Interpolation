import BiranIIOriginalRatioPlaneBaseChange

/-! Restriction of the very same ratio-graph section to the physical affine
open base. The two graph coordinates are carried by its actual Γ-map. -/
namespace BiranII.OriginalPrincipalRatioGraph
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalRatioPlaneBaseChange
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

private theorem coefficientSquare {k R T : Type u} [CommRing k] [CommRing R] [CommRing T]
    (f : Polynomial k →+* R) (u : R →+* T) :
    IsPullback (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin 2) u)))
      (Spec.map (CommRingCat.ofHom (MvPolynomial.C : T →+* MvPolynomial (Fin 2) T)))
      (Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin 2) R)))
      (Spec.map (CommRingCat.ofHom u)) := by
  let B := CommRingCat.of (Polynomial k)
  let X := CommRingCat.of (MvPolynomial (Fin 2) (Polynomial k))
  let Rb := CommRingCat.of R
  let Tb := CommRingCat.of T
  let Pr := CommRingCat.of (MvPolynomial (Fin 2) R)
  let Pt := CommRingCat.of (MvPolynomial (Fin 2) T)
  let ff : B ⟶ Rb := CommRingCat.ofHom f
  let uu : Rb ⟶ Tb := CommRingCat.ofHom u
  let ffT : B ⟶ Tb := CommRingCat.ofHom (u.comp f)
  let uP : Pr ⟶ Pt := CommRingCat.ofHom (MvPolynomial.map u)
  let fP : X ⟶ Pr := CommRingCat.ofHom (MvPolynomial.map f)
  let fPT : X ⟶ Pt := CommRingCat.ofHom (MvPolynomial.map (u.comp f))
  let cR : Rb ⟶ Pr := CommRingCat.ofHom MvPolynomial.C
  let cT : Tb ⟶ Pt := CommRingCat.ofHom MvPolynomial.C
  let cB : B ⟶ X := CommRingCat.ofHom MvPolynomial.C
  have hbase : ff ≫ uu = ffT := rfl
  have hplane : fP ≫ uP = fPT :=
    CommRingCat.hom_ext (RingHom.ext fun x => MvPolynomial.map_map f u x)
  have hcoeff : cR ≫ uP = uu ≫ cT :=
    CommRingCat.hom_ext (RingHom.ext fun x => MvPolynomial.map_C u x)
  have hc : Spec.map cT ≫ Spec.map uu = Spec.map uP ≫ Spec.map cR :=
    (Spec.map_comp uu cT).symm.trans
      ((congrArg Spec.map hcoeff.symm).trans (Spec.map_comp cR uP))
  have hP : Spec.map uP ≫ Spec.map fP = Spec.map fPT :=
    (Spec.map_comp fP uP).symm.trans (congrArg Spec.map hplane)
  have hB : Spec.map uu ≫ Spec.map ff = Spec.map ffT :=
    (Spec.map_comp ff uu).symm.trans (congrArg Spec.map hbase)
  have baseR : IsPullback (Spec.map cR) (Spec.map fP) (Spec.map ff) (Spec.map cB) :=
    (actual_original_ratio_plane_coefficient_cartesian f).flip
  have baseT : IsPullback (Spec.map cT) (Spec.map fPT) (Spec.map ffT) (Spec.map cB) :=
    (actual_original_ratio_plane_coefficient_cartesian (u.comp f)).flip
  have outer : IsPullback (Spec.map cT) (Spec.map uP ≫ Spec.map fP)
      (Spec.map uu ≫ Spec.map ff) (Spec.map cB) := by
    rw [hP, hB]
    exact baseT
  exact (outer.of_bot hc baseR).flip

private theorem graphOnCoefficientSquare {R T : Type u} [CommRing R] [CommRing T]
    (u : R →+* T) (q : Fin 2 → R)
    (H : IsPullback (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin 2) u)))
      (Spec.map (CommRingCat.ofHom (MvPolynomial.C : T →+* MvPolynomial (Fin 2) T)))
      (Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin 2) R)))
      (Spec.map (CommRingCat.ofHom u))) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (MvPolynomial.eval (fun i => u (q i)))))
      (Spec.map (CommRingCat.ofHom u))
      (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin 2) u)))
      (Spec.map (CommRingCat.ofHom (MvPolynomial.eval q))) := by
  let Rb := CommRingCat.of R
  let Tb := CommRingCat.of T
  let Pr := CommRingCat.of (MvPolynomial (Fin 2) R)
  let Pt := CommRingCat.of (MvPolynomial (Fin 2) T)
  let cR : Rb ⟶ Pr := CommRingCat.ofHom MvPolynomial.C
  let cT : Tb ⟶ Pt := CommRingCat.ofHom MvPolynomial.C
  let eR : Pr ⟶ Rb := CommRingCat.ofHom (MvPolynomial.eval q)
  let eT : Pt ⟶ Tb := CommRingCat.ofHom (MvPolynomial.eval (fun i => u (q i)))
  let uu : Rb ⟶ Tb := CommRingCat.ofHom u
  let uP : Pr ⟶ Pt := CommRingCat.ofHom (MvPolynomial.map u)
  have hcomm : uP ≫ eT = eR ≫ uu := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact (MvPolynomial.eval_map u (fun i => u (q i)) x).trans
      (MvPolynomial.eval₂_comp u q x).symm
  have hmark : Spec.map eT ≫ Spec.map uP = Spec.map uu ≫ Spec.map eR :=
    (Spec.map_comp uP eT).symm.trans
      ((congrArg Spec.map hcomm).trans (Spec.map_comp eR uu))
  have hR : Spec.map eR ≫ Spec.map cR = 𝟙 (Spec Rb) :=
    (Spec.map_comp cR eR).symm.trans ((congrArg Spec.map
      (show cR ≫ eR = 𝟙 Rb from CommRingCat.hom_ext
        (RingHom.ext fun x => MvPolynomial.eval_C x))).trans (Spec.map_id Rb))
  have hT : Spec.map eT ≫ Spec.map cT = 𝟙 (Spec Tb) :=
    (Spec.map_comp cT eT).symm.trans ((congrArg Spec.map
      (show cT ≫ eT = 𝟙 Tb from CommRingCat.hom_ext
        (RingHom.ext fun x => MvPolynomial.eval_C x))).trans (Spec.map_id Tb))
  have outer : IsPullback (Spec.map eT ≫ Spec.map cT)
      (Spec.map uu) (Spec.map uu) (Spec.map eR ≫ Spec.map cR) := by
    rw [hT, hR]
    exact IsPullback.of_id_fst
  exact outer.of_right hmark H.flip

variable {R : Type u} [CommRing R]

def originalPrincipalRatioCoeff (D : (Spec (CommRingCat.of R)).Opens) [IsAffine D.toScheme] :
    CommRingCat.of R ⟶ Γ(D.toScheme, ⊤) :=
  Spec.preimage (D.toScheme.isoSpec.inv ≫ D.ι)

theorem actual_original_principal_ratio_coeff_readback
    (D : (Spec (CommRingCat.of R)).Opens) [IsAffine D.toScheme] :
    Spec.map (originalPrincipalRatioCoeff D) = D.toScheme.isoSpec.inv ≫ D.ι :=
  Spec.map_preimage _

/-- The actual affine target plane above the same original open base,
with its genuine `Spec.preimage` coefficient arrow. -/
theorem actual_original_principal_ratio_coefficient_cartesian
    {k : Type u} [Field k] [Algebra k R]
    (t : R) (D : (Spec (CommRingCat.of R)).Opens) [IsAffine D.toScheme] :
    let Dc : CommRingCat := Γ(D.toScheme, ⊤)
    let u : R →+* Dc := (originalPrincipalRatioCoeff D).hom
    IsPullback (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin 2) u)))
      (Spec.map (CommRingCat.ofHom (MvPolynomial.C : Dc →+* MvPolynomial (Fin 2) Dc)))
      (Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin 2) R)))
      (D.toScheme.isoSpec.inv ≫ D.ι) := by
  let Dc : CommRingCat := Γ(D.toScheme, ⊤)
  let u : R →+* Dc := (originalPrincipalRatioCoeff D).hom
  let f : Polynomial k →+* R := Polynomial.eval₂RingHom (algebraMap k R) t
  have h := coefficientSquare f u
  have hu : Spec.map (CommRingCat.ofHom u) = D.toScheme.isoSpec.inv ≫ D.ι := by
    change Spec.map (originalPrincipalRatioCoeff D) = _
    exact actual_original_principal_ratio_coeff_readback D
  rw [hu] at h
  exact h

theorem actual_original_principal_ratio_graph_cartesian
    {k : Type u} [Field k] [Algebra k R]
    (t : R) (D : (Spec (CommRingCat.of R)).Opens) [IsAffine D.toScheme] (q : Fin 2 → R) :
    let Dc : CommRingCat := Γ(D.toScheme, ⊤)
    let u : R →+* Dc := (originalPrincipalRatioCoeff D).hom
    IsPullback
      (Spec.map (CommRingCat.ofHom (MvPolynomial.eval (fun i => u (q i)))))
      (D.toScheme.isoSpec.inv ≫ D.ι)
      (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin 2) u)))
      (Spec.map (CommRingCat.ofHom (MvPolynomial.eval q))) := by
  let Dc : CommRingCat := Γ(D.toScheme, ⊤)
  let u : R →+* Dc := (originalPrincipalRatioCoeff D).hom
  let f : Polynomial k →+* R := Polynomial.eval₂RingHom (algebraMap k R) t
  have h := graphOnCoefficientSquare u q (coefficientSquare f u)
  have hu : Spec.map (CommRingCat.ofHom u) = D.toScheme.isoSpec.inv ≫ D.ι := by
    change Spec.map (originalPrincipalRatioCoeff D) = _
    exact actual_original_principal_ratio_coeff_readback D
  rw [hu] at h
  exact h

end
end BiranII.OriginalPrincipalRatioGraph
