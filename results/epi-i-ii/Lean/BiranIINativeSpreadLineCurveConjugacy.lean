import BiranIINativeProperCurveProductDegreeConstant

/-! Actual same-line degree comparison on the original fixed
proper curve. The coefficient points and their conjugate are
connected through the given literal integral affine parameter
D (the actual common image scalar extension). The native
σ-action τ on Y and actual spread map j are the canonical
pullback maps preserving their two projections. Pull back the
SAME spread line once to C ×_K Spec D; its restrictions to the
two actual rational fibres have exactly equal degree. No
existence of a spread or a countable model is assumed here
beyond the given actual geometric data. -/
namespace BiranII.NativeSpreadLineCurveConjugacy
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_spread_line_curve_conjugacy
    (k K D : Type u) [Field k] [Field K] [Algebra k K]
    [CommRing D] [Algebra K D] [IsDomain D] [IsNoetherianRing D]
    (σ : K ≃ₐ[k] K) {X U : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) (q : U ⟶ Spec (.of k))
    (u : Spec (.of K) ⟶ U)
    (hu : u ≫ q = Spec.map (CommRingCat.ofHom (algebraMap k K)))
    (u₀ u₁ : D →ₐ[K] K) (γ : Spec (.of D) ⟶ U)
    (hGround : γ ≫ q = Spec.map (CommRingCat.ofHom (algebraMap K D)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k K)))
    (hPoint₀ : Spec.map (CommRingCat.ofHom u₀.toRingHom) ≫ γ = u)
    (hPoint₁ : Spec.map (CommRingCat.ofHom u₁.toRingHom) ≫ γ =
      Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom) ≫ u) :
    let g := Spec.map (CommRingCat.ofHom (algebraMap k K))
    let s := Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom)
    let Y := pullback g p
    let V := pullback q p
    let πK := pullback.fst g p
    let πX := pullback.snd g p
    ∃ (τ : Y ≅ Y) (j : Y ⟶ V),
      τ.hom ≫ πK = πK ≫ s ∧ τ.hom ≫ πX = πX ∧
      j ≫ pullback.fst q p = πK ≫ u ∧ j ≫ pullback.snd q p = πX ∧
      ∀ M : LineBundleClass V, ∀ {C : Scheme.{u}} [C.Over (Spec (.of K))]
        [IsProper (C ↘ Spec (.of K))] [RelativeDimensionLE 1 (C ↘ Spec (.of K))]
        (f : C ⟶ Y) (_hf : f ≫ πK = C ↘ Spec (.of K)),
        LineBundleClass.eulerDegree K
          (LineBundleClass.pullback f (LineBundleClass.pullback j M)) =
        LineBundleClass.eulerDegree K
          (LineBundleClass.pullback f
            (LineBundleClass.pullback τ.hom (LineBundleClass.pullback j M))) := by
  classical
  intro g s Y V πK πX
  have hsRing : CommRingCat.ofHom (algebraMap k K) ≫
      CommRingCat.ofHom σ.toRingEquiv.toRingHom = CommRingCat.ofHom (algebraMap k K) := by
    apply CommRingCat.hom_ext
    ext x
    exact σ.commutes x
  have hs : s ≫ g = g := by
    change Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k K)) = _
    rw [← Spec.map_comp,hsRing]
  have hY : πK ≫ g = πX ≫ p := pullback.condition
  let w : Y ⟶ Y := pullback.lift (πK ≫ s) πX (by rw [Category.assoc,hs,hY])
  have hwK : w ≫ πK = πK ≫ s := pullback.lift_fst _ _ _
  have hwX : w ≫ πX = πX := pullback.lift_snd _ _ _
  let _ : IsIso s := inferInstanceAs (IsIso (Spec.map σ.toRingEquiv.toCommRingCatIso.hom))
  have Houter : IsPullback (w ≫ πX) πK p (s ≫ g) := by
    rw [hwX,hs]
    exact (IsPullback.of_hasPullback g p).flip
  have Hw : IsPullback w πK πK s :=
    Houter.of_right hwK (IsPullback.of_hasPullback g p).flip
  let _ : IsIso w := Hw.isIso_fst_of_isIso
  let j : Y ⟶ V := pullback.lift (πK ≫ u) πX (by rw [Category.assoc,hu,hY])
  have hjU : j ≫ pullback.fst q p = πK ≫ u := pullback.lift_fst _ _ _
  have hjX : j ≫ pullback.snd q p = πX := pullback.lift_snd _ _ _
  refine ⟨asIso w,j,hwK,hwX,hjU,hjX,?_⟩
  intro M C _ _ _ f hf
  let pC : C ⟶ Spec (.of K) := C ↘ Spec (.of K)
  let qD := Spec.map (CommRingCat.ofHom (algebraMap K D))
  let a₀ := Spec.map (CommRingCat.ofHom u₀.toRingHom)
  let a₁ := Spec.map (CommRingCat.ofHom u₁.toRingHom)
  let Z := pullback pC qD
  let zC := pullback.fst pC qD
  let zD := pullback.snd pC qD
  have hZ : zC ≫ pC = zD ≫ qD := pullback.condition
  obtain ⟨l₀,l₁,hJ₀,hJ₁,hR₀,hR₁,_H₀,_H₁,hDeg⟩ :=
    BiranII.NativeProperCurveProductDegreeConstant.actual_native_proper_curve_product_degree_constant
      K D (C := C) u₀ u₁
  have hComm : (zD ≫ γ) ≫ q = (zC ≫ (f ≫ πX)) ≫ p := by
    calc
      _ = zD ≫ (γ ≫ q) := Category.assoc _ _ _
      _ = zD ≫ (qD ≫ g) := congrArg (fun a : Spec (.of D) ⟶ Spec (.of k) => zD ≫ a) hGround
      _ = (zD ≫ qD) ≫ g := (Category.assoc _ _ _).symm
      _ = (zC ≫ pC) ≫ g := congrArg (fun a : Z ⟶ Spec (.of K) => a ≫ g) hZ.symm
      _ = (zC ≫ (f ≫ πK)) ≫ g :=
        congrArg (fun a : C ⟶ Spec (.of K) => (zC ≫ a) ≫ g) hf.symm
      _ = zC ≫ (f ≫ (πK ≫ g)) := by simp only [Category.assoc]
      _ = zC ≫ (f ≫ (πX ≫ p)) := congrArg
        (fun a : Y ⟶ Spec (.of k) => zC ≫ (f ≫ a)) hY
      _ = _ := by simp only [Category.assoc]
  let F : Z ⟶ V := pullback.lift (zD ≫ γ) (zC ≫ (f ≫ πX)) hComm
  have hF₀ : F ≫ pullback.fst q p = zD ≫ γ := pullback.lift_fst _ _ _
  have hF₁ : F ≫ pullback.snd q p = zC ≫ (f ≫ πX) := pullback.lift_snd _ _ _
  have hRead₀ : l₀ ≫ F = f ≫ j := by
    apply pullback.hom_ext
    · calc
        _ = l₀ ≫ (zD ≫ γ) := by rw [Category.assoc,hF₀]
        _ = (l₀ ≫ zD) ≫ γ := (Category.assoc _ _ _).symm
        _ = (pC ≫ a₀) ≫ γ := congrArg (fun a : C ⟶ Spec (.of D) => a ≫ γ) hR₀
        _ = pC ≫ (a₀ ≫ γ) := Category.assoc _ _ _
        _ = pC ≫ u := congrArg (fun a : Spec (.of K) ⟶ U => pC ≫ a) hPoint₀
        _ = (f ≫ πK) ≫ u := congrArg (fun a : C ⟶ Spec (.of K) => a ≫ u) hf.symm
        _ = _ := by simp only [Category.assoc,hjU]
    · calc
        _ = l₀ ≫ (zC ≫ (f ≫ πX)) := by rw [Category.assoc,hF₁]
        _ = (l₀ ≫ zC) ≫ (f ≫ πX) := (Category.assoc _ _ _).symm
        _ = f ≫ πX := by rw [hJ₀,Category.id_comp]
        _ = _ := by rw [Category.assoc,hjX]
  have hRead₁ : l₁ ≫ F = (f ≫ w) ≫ j := by
    apply pullback.hom_ext
    · calc
        _ = l₁ ≫ (zD ≫ γ) := by rw [Category.assoc,hF₀]
        _ = (l₁ ≫ zD) ≫ γ := (Category.assoc _ _ _).symm
        _ = (pC ≫ a₁) ≫ γ := congrArg (fun a : C ⟶ Spec (.of D) => a ≫ γ) hR₁
        _ = pC ≫ (a₁ ≫ γ) := Category.assoc _ _ _
        _ = pC ≫ (s ≫ u) := congrArg (fun a : Spec (.of K) ⟶ U => pC ≫ a) hPoint₁
        _ = (f ≫ πK) ≫ (s ≫ u) := congrArg (fun a : C ⟶ Spec (.of K) => a ≫ (s ≫ u)) hf.symm
        _ = f ≫ ((w ≫ πK) ≫ u) := by simp only [hwK,Category.assoc]
        _ = _ := by simp only [Category.assoc,hjU]
    · calc
        _ = l₁ ≫ (zC ≫ (f ≫ πX)) := by rw [Category.assoc,hF₁]
        _ = (l₁ ≫ zC) ≫ (f ≫ πX) := (Category.assoc _ _ _).symm
        _ = f ≫ πX := by rw [hJ₁,Category.id_comp]
        _ = _ := by simp only [Category.assoc,hjX,hwX]
  obtain ⟨L,rfl⟩ := LineBundleClass.mk_surjective M
  let LZ := (InvertibleSheaf.pullback F).obj L
  have hEq := hDeg LZ
  have hCl : LineBundleClass.eulerDegree K
      (LineBundleClass.pullback l₀ (LineBundleClass.pullback F (LineBundleClass.mk L))) =
      LineBundleClass.eulerDegree K
        (LineBundleClass.pullback l₁ (LineBundleClass.pullback F (LineBundleClass.mk L))) := by
    simpa only [LZ,LineBundleClass.pullback_mk,LineBundleClass.eulerDegree_mk] using hEq
  simp only [LineBundleClass.pullback_comp,hRead₀,hRead₁] at hCl
  change LineBundleClass.eulerDegree K (LineBundleClass.pullback f
      (LineBundleClass.pullback j (LineBundleClass.mk L))) =
    LineBundleClass.eulerDegree K (LineBundleClass.pullback f
      (LineBundleClass.pullback w (LineBundleClass.pullback j (LineBundleClass.mk L))))
  simpa only [LineBundleClass.pullback_comp,Category.assoc] using hCl

end
end BiranII.NativeSpreadLineCurveConjugacy
