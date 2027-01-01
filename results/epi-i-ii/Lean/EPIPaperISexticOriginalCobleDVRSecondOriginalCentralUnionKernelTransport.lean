import EPIPaperISexticOriginalCobleDVRSecondGlobalOriginalOldClosure

/-! For the actual coefficient closed immersion, the ambient
intersection identity is exactly the central schematic-union
identity. This is a transport, not a proof of either assertion. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
universe u

private theorem map_injective_on_closed_immersion {X Y : Scheme.{u}} (i : X ⟶ Y)
    [IsClosedImmersion i] : Function.Injective (fun D : X.IdealSheafData => D.map i) := by
  have h (D : X.IdealSheafData) : (D.map i).comap i = D := by
    let j := D.subschemeι
    let b := j ≫ i
    have hP : IsPullback j (𝟙 _) i b :=
      (IsPullback.of_horiz_isIso_mono (fst := 𝟙 _) (snd := j)
        (f := b) (g := i) ⟨(Category.id_comp b).trans rfl⟩).flip
    let q := pullback.fst i b
    have hK : j.ker = q.ker :=
      (congrArg Scheme.Hom.ker hP.isoPullback_hom_fst).symm.trans
        (Scheme.Hom.ker_comp_of_isIso hP.isoPullback.hom q)
    have hPker : q.ker = b.ker.comap i := Scheme.IdealSheafData.ker_fst_of_isClosedImmersion b i
    exact (hK.trans hPker).symm.trans (Scheme.IdealSheafData.ker_subschemeι D)
  intro D E q
  exact (h D).symm.trans ((congrArg (fun I : Y.IdealSheafData => I.comap i) q).trans (h E))

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

theorem originalCobleDVRSecond_central_union_iff_ambient_kernel_intersection :
    let x := originalCobleDVRSecondOldClosureToCentral K v
    let w := originalCobleDVRSecondGlobalWToCentral K v
    let c := originalCobleDVRSecondCentralToGlobal K v
    (x.ker ⊓ w.ker = ⊥) ↔
      ((x ≫ c).ker ⊓ (originalCobleDVRSecondGlobalWToSecond K v).ker = c.ker) := by
  let x := originalCobleDVRSecondOldClosureToCentral K v
  let w := originalCobleDVRSecondGlobalWToCentral K v
  let c := originalCobleDVRSecondCentralToGlobal K v
  let _ : IsClosedImmersion c := MorphismProperty.of_isPullback
    (originalCobleDVRSecondCentralOverOld_cartesian K v).flip (originalCobleDVROldToFirst_isClosedImmersion K v)
  have h₁ : (x.ker ⊓ w.ker).map c =
      (x ≫ c).ker ⊓ (originalCobleDVRSecondGlobalWToSecond K v).ker :=
    (Scheme.IdealSheafData.map_inf x.ker w.ker c).trans
      (congrArg₂ (· ⊓ ·) (Scheme.IdealSheafData.map_ker x c)
        ((Scheme.IdealSheafData.map_ker w c).trans
          (congrArg Scheme.Hom.ker
            (originalCobleDVRSecondGlobalWToCentral_over_ambient K v))))
  have h₀ : (⊥ : (OriginalCobleDVRSecondCentralFibre K v).IdealSheafData).map c = c.ker :=
    Scheme.IdealSheafData.map_bot c
  constructor
  · intro h
    exact h₁.symm.trans ((congrArg (fun L => L.map c) h).trans h₀)
  · intro h
    exact map_injective_on_closed_immersion c (h₁.trans (h.trans h₀.symm))

end EPIPaperISexticProj.E0AlgebraicSpecialization
