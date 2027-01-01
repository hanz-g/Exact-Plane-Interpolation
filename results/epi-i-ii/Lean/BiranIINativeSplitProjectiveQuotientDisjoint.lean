import BiranIINativeHirzebruchNegativeSection

/-! For two genuine projective quotient maps induced by q₀,q₁,
a right inverse i₀ with i₀ q₁=0 separates their images. Work in
the same actual relative-Proj affine chart, choose a degree-one
homogeneous element nonvanishing at the first point, lift it by
i₀, and observe its image in the second graded algebra is zero.
This is disjointness of actual scheme maps, not a hypothesis on
the distinguished Hirzebruch sections. -/
namespace BiranII.NativeSplitProjectiveQuotientDisjoint
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DirectSum
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.ProjectiveBundles
open BiranII.NativeHirzebruchNegativeSection
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_split_projective_quotient_maps_disjoint
    {P : Scheme.{u}} (F G H : QuasicoherentSheaf P)
    (q : (F.obj : P.Modules) ⟶ G.obj) (r : (F.obj : P.Modules) ⟶ H.obj)
    [Epi q] [Epi r] (i : (G.obj : P.Modules) ⟶ F.obj)
    (hq : i ≫ q = 𝟙 (G.obj : P.Modules)) (hr : i ≫ r = 0) :
    Disjoint (Set.range (nativeProjectiveQuotientMap F G q))
      (Set.range (nativeProjectiveQuotientMap F H r)) := by
  classical
  let B := ((gradedSymmetricAlgebra P).obj F).obj
  let A := ((gradedSymmetricAlgebra P).obj G).obj
  let C := ((gradedSymmetricAlgebra P).obj H).obj
  let φ : B ⟶ A := ((gradedSymmetricAlgebra P).map (ObjectProperty.homMk q)).hom
  let ψ : B ⟶ C := ((gradedSymmetricAlgebra P).map (ObjectProperty.homMk r)).hom
  let _ : Epi (φ.hom.hom 1) := QuasicoherentSheaf.epi_gradedSymmetricAlgebra_map_one F q
  let _ : Epi (ψ.hom.hom 1) := QuasicoherentSheaf.epi_gradedSymmetricAlgebra_map_one F r
  let hφ := CommMon.irrelevant_le_map_of_epi_one φ
    (isGeneratedInDegreeOne_gradedSymmetricAlgebra G)
  let hψ := CommMon.irrelevant_le_map_of_epi_one ψ
    (isGeneratedInDegreeOne_gradedSymmetricAlgebra H)
  let f := CommMon.relativeProjMap φ hφ
  let g := CommMon.relativeProjMap ψ hψ
  change Disjoint (Set.range f) (Set.range g)
  refine Set.disjoint_left.mpr ?_
  rintro x ⟨y,hy⟩ ⟨z,hz⟩
  have hxy : f y = g z := hy.trans hz.symm
  obtain ⟨U,y₀,hy₀⟩ : ∃ (U : P.AffineZariskiSite) (y₀ : Proj (A.gradedSectionsGrading U.toOpens)),
      A.relativeProjCover.f U y₀ = y := A.relativeProjCover.exists_eq y
  have hyU : y ∈ A.relativeProjToBase ⁻¹ᵁ U.toOpens := by
    rw [A.relativeProjToBase_preimage U]
    exact ⟨y₀,hy₀⟩
  have hfU : f y ∈ B.relativeProjToBase ⁻¹ᵁ U.toOpens := by
    change y ∈ f ⁻¹ᵁ (B.relativeProjToBase ⁻¹ᵁ U.toOpens)
    exact (congrArg (fun W : A.relativeProj.Opens => y ∈ W)
      (CommMon.relativeProjMap_preimage_relativeProjToBase_preimage φ hφ U.toOpens)).mpr hyU
  have hzU : z ∈ C.relativeProjToBase ⁻¹ᵁ U.toOpens := by
    have hh : z ∈ g ⁻¹ᵁ (B.relativeProjToBase ⁻¹ᵁ U.toOpens) := by
      change g z ∈ B.relativeProjToBase ⁻¹ᵁ U.toOpens
      rw [← hxy]
      exact hfU
    exact (congrArg (fun W : C.relativeProj.Opens => z ∈ W)
      (CommMon.relativeProjMap_preimage_relativeProjToBase_preimage ψ hψ U.toOpens)).mp hh
  rw [C.relativeProjToBase_preimage U] at hzU
  obtain ⟨z₀,hz₀⟩ := Scheme.Hom.mem_opensRange.mp hzU
  let a := Proj.map (CommMon.gradedSectionsGradedHom φ U.toOpens) (hφ U.toOpens U.property)
  let c := Proj.map (CommMon.gradedSectionsGradedHom ψ U.toOpens) (hψ U.toOpens U.property)
  have ha : f (A.relativeProjCover.f U y₀) = B.relativeProjCover.f U (a y₀) :=
    congr($(CommMon.ι_relativeProjMap φ hφ U) y₀)
  have hc : g (C.relativeProjCover.f U z₀) = B.relativeProjCover.f U (c z₀) :=
    congr($(CommMon.ι_relativeProjMap ψ hψ U) z₀)
  have hs : a y₀ = c z₀ :=
    (B.relativeProjCover.f U).isOpenEmbedding.injective
      (ha.symm.trans ((congrArg (fun y => f y) hy₀).trans
        (hxy.trans ((congrArg (fun z => g z) hz₀).symm.trans hc))))
  obtain ⟨b,hb,hD⟩ := CommMon.exists_mem_basicOpen_gradedSectionsGradedHom_of_epi_one
    φ U.toOpens U.property
    (CommMon.isGeneratedInDegreeOne_iff_adjoin_zero_union_one_eq_top.mp
      (isGeneratedInDegreeOne_gradedSymmetricAlgebra G) U.toOpens U.property) y₀
  obtain ⟨b₁,rfl⟩ := DirectSum.mem_summand.mp hb
  let u : Γ(A.X 1,U.toOpens) := (φ.hom.hom 1).app U.toOpens b₁
  let w : Γ(G.obj,U.toOpens) := (gradedSymmetricAlgebraXOneIso G).hom.app U.toOpens u
  let MF : P.Modules := F.obj
  let MG : P.Modules := G.obj
  let MH : P.Modules := H.obj
  let iΓ := (Scheme.Modules.Hom.app (X := P) (M := MG) (N := MF) i U.toOpens).hom
  let qΓ := (Scheme.Modules.Hom.app (X := P) (M := MF) (N := MG) q U.toOpens).hom
  let rΓ := (Scheme.Modules.Hom.app (X := P) (M := MF) (N := MH) r U.toOpens).hom
  let v : Γ(F.obj,U.toOpens) := iΓ w
  let d : Γ(B.X 1,U.toOpens) := (gradedSymmetricAlgebraXOneIso F).inv.app U.toOpens v
  let b' := DirectSum.of (fun n => Γ(B.X n,U.toOpens)) 1 d
  have hWq : qΓ v = w := by
    have h := congrArg (fun f : MG ⟶ MG =>
      (Scheme.Modules.Hom.app (X := P) f U.toOpens).hom w) hq
    exact h
  have hWr : rΓ v = 0 := by
    have h := congrArg (fun f : MG ⟶ MH =>
      (Scheme.Modules.Hom.app (X := P) f U.toOpens).hom w) hr
    exact h
  have hInv : (gradedSymmetricAlgebraXOneIso G).inv.app U.toOpens w = u :=
    congr($((gradedSymmetricAlgebraXOneIso G).hom_inv_id).app U.toOpens u)
  have hNatq := gradedSymmetricAlgebraXOneIso_inv_naturality (ObjectProperty.homMk q : F ⟶ G)
  have hNatr := gradedSymmetricAlgebraXOneIso_inv_naturality (ObjectProperty.homMk r : F ⟶ H)
  let αG := (Scheme.Modules.Hom.app (X := P) (M := MG) (N := A.X 1)
    (gradedSymmetricAlgebraXOneIso G).inv U.toOpens).hom
  let αH := (Scheme.Modules.Hom.app (X := P) (M := MH) (N := C.X 1)
    (gradedSymmetricAlgebraXOneIso H).inv U.toOpens).hom
  have hφd : (φ.hom.hom 1).app U.toOpens d = u := by
    calc
      _ = αG (qΓ v) := by
        have h := congrArg (fun f : MF ⟶ A.X 1 =>
          (Scheme.Modules.Hom.app (X := P) f U.toOpens).hom v) hNatq
        exact h
      _ = _ := (congrArg αG hWq).trans hInv
  have hψd : (ψ.hom.hom 1).app U.toOpens d = 0 := by
    calc
      _ = αH (rΓ v) := by
        have h := congrArg (fun f : MF ⟶ C.X 1 =>
          (Scheme.Modules.Hom.app (X := P) f U.toOpens).hom v) hNatr
        exact h
      _ = 0 := (congrArg αH hWr).trans (map_zero αH)
  have hφb : CommMon.gradedSectionsGradedHom φ U.toOpens b' =
      CommMon.gradedSectionsGradedHom φ U.toOpens (DirectSum.of _ 1 b₁) := by
    calc
      _ = DirectSum.of _ 1 ((φ.hom.hom 1).app U.toOpens d) :=
        (CommMon.gradedSectionsGradedHom_apply φ U.toOpens b').trans
          (CommMon.gradedSectionsMap_of φ U.toOpens 1 d)
      _ = DirectSum.of _ 1 u := congrArg (DirectSum.of _ 1) hφd
      _ = _ := ((CommMon.gradedSectionsGradedHom_apply φ U.toOpens _).trans
        (CommMon.gradedSectionsMap_of φ U.toOpens 1 b₁)).symm
  have hψb : CommMon.gradedSectionsGradedHom ψ U.toOpens b' = 0 := by
    calc
      _ = DirectSum.of _ 1 ((ψ.hom.hom 1).app U.toOpens d) :=
        (CommMon.gradedSectionsGradedHom_apply ψ U.toOpens b').trans
          (CommMon.gradedSectionsMap_of ψ U.toOpens 1 d)
      _ = DirectSum.of _ 1 (0 : Γ(C.X 1,U.toOpens)) := congrArg (DirectSum.of _ 1) hψd
      _ = 0 := map_zero (DirectSum.of _ 1)
  have hD' : a y₀ ∈ Proj.basicOpen (B.gradedSectionsGrading U.toOpens) b' := by
    change y₀ ∈ Proj.basicOpen _ (CommMon.gradedSectionsGradedHom φ U.toOpens b')
    rw [hφb]
    exact hD
  have hZ : z₀ ∈ Proj.basicOpen (C.gradedSectionsGrading U.toOpens)
      (CommMon.gradedSectionsGradedHom ψ U.toOpens b') := by
    change c z₀ ∈ Proj.basicOpen (B.gradedSectionsGrading U.toOpens) b'
    rwa [← hs]
  rw [hψb,Proj.basicOpen_zero] at hZ
  exact hZ

end
end BiranII.NativeSplitProjectiveQuotientDisjoint
