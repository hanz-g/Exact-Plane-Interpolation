import EPINativeClosedAffineSections
import EPINativeOriginalCrossingSpatialThickening

/-! Actual first spatial point inside the same doubled rational point.
The reduction map on native sections is the real closed pullback followed
by the inverse of the canonical composite-pullback isomorphism. It is
onto, and commutes with the original global section restriction. This
geometric carrier is independent of any finite projected kernel. -/
namespace EPI.NativeSpatialDoubleReduction
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory
open Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
universe u

private theorem restrict_step {X A B : Scheme.{u}} [IsAffine A] [IsAffine B]
    (N : X.Modules) [N.IsQuasicoherent]
    (i : B ⟶ X) (j : A ⟶ X) (a : A ⟶ B) [IsClosedImmersion a] (ha : a ≫ i = j) :
    let N₂ := (Scheme.Modules.pullback i).obj N
    let N₁ := (Scheme.Modules.pullback j).obj N
    let e : N₁ ≅ (Scheme.Modules.pullback a).obj N₂ :=
      ((Scheme.Modules.pullbackCongr ha).symm.app N) ≪≫
        ((Scheme.Modules.pullbackComp a i).symm.app N)
    ∃ (φ : Γ(N₂,⊤) → Γ(N₁,⊤)), Function.Surjective φ ∧
      (∀ s : Γ(N,⊤), φ (i.pullbackSectionsLE N ⊤ ⊤ i.preimage_top.ge s) =
        j.pullbackSectionsLE N ⊤ ⊤ j.preimage_top.ge s) ∧
      ∀ z : Γ(N₂,⊤), φ z = e.inv.app ⊤ (a.pullbackSectionsLE N₂ ⊤ ⊤ a.preimage_top.ge z) := by
  let N₂ : B.Modules := (Scheme.Modules.pullback i).obj N
  let N₁ : A.Modules := (Scheme.Modules.pullback j).obj N
  let : N₂.IsQuasicoherent := Scheme.Modules.isQuasicoherent_pullback i N
  let e : N₁ ≅ (Scheme.Modules.pullback a).obj N₂ :=
    ((Scheme.Modules.pullbackCongr ha).symm.app N) ≪≫
      ((Scheme.Modules.pullbackComp a i).symm.app N)
  let ev₂ := i.pullbackSectionsLE N ⊤ ⊤ i.preimage_top.ge
  let ev₁ := j.pullbackSectionsLE N ⊤ ⊤ j.preimage_top.ge
  let red := a.pullbackSectionsLE N₂ ⊤ ⊤ a.preimage_top.ge
  have hSurj := EPI.NativeClosedAffineSections.actual_native_closed_affine_pullback_sections_surjective a N₂
  have hRead (s : Γ(N,⊤)) : e.hom.app ⊤ (ev₁ s) = red (ev₂ s) := by
    change e.hom.app ⊤ (j.pullbackSectionsLE N ⊤ ⊤ j.preimage_top.ge s) =
      a.pullbackSectionsLE N₂ ⊤ ⊤ a.preimage_top.ge
        (i.pullbackSectionsLE N ⊤ ⊤ i.preimage_top.ge s)
    rw [j.pullbackSectionsLE_top,a.pullbackSectionsLE_top,i.pullbackSectionsLE_top]
    have h := i.pullbackSections_comp_of_eq N a ha s
    simp only [e,Iso.trans_hom,Iso.symm_hom,Iso.app_hom,
      Scheme.Modules.Hom.comp_app]
    exact h
  let φ : Γ(N₂,⊤) → Γ(N₁,⊤) := fun z => e.inv.app ⊤ (red z)
  have hPhi : Function.Surjective φ :=
    (ConcreteCategory.bijective_of_isIso (e.inv.app ⊤)).surjective.comp hSurj
  refine ⟨φ,hPhi,?_,fun _ => rfl⟩
  intro s
  change e.inv.app ⊤ (red (ev₂ s)) = ev₁ s
  calc
    _ = e.inv.app ⊤ (e.hom.app ⊤ (ev₁ s)) :=
      congrArg (fun t : Γ((Scheme.Modules.pullback a).obj N₂,⊤) =>
        e.inv.app ⊤ t) (hRead s).symm
    _ = ev₁ s := by
      have h := congrArg (fun f : N₁ ⟶ N₁ => f.app ⊤ (ev₁ s)) e.hom_inv_id
      simpa only [Scheme.Modules.Hom.comp_app,ConcreteCategory.comp_apply,
        Scheme.Modules.Hom.id_app,ConcreteCategory.id_apply] using h


set_option maxHeartbeats 1200000 in
private theorem restrict_ideal {X : Scheme.{u}} (N : X.Modules) [N.IsQuasicoherent]
    {H J : X.IdealSheafData} [IsAffine H.subscheme] (hI : H ≤ J) :
    let j := J.subschemeι
    let i := H.subschemeι
    let N₂ := (Scheme.Modules.pullback i).obj N
    let N₁ := (Scheme.Modules.pullback j).obj N
    ∃ (φ : Γ(N₂,⊤) → Γ(N₁,⊤)), Function.Surjective φ ∧
      (∀ s : Γ(N,⊤), φ (i.pullbackSectionsLE N ⊤ ⊤ i.preimage_top.ge s) =
        j.pullbackSectionsLE N ⊤ ⊤ j.preimage_top.ge s) ∧
      ∃ h : H ≤ J,
        let a := Scheme.IdealSheafData.inclusion h
        let ha : a ≫ i = j := Scheme.IdealSheafData.inclusion_subschemeι h
        let e : N₁ ≅ (Scheme.Modules.pullback a).obj N₂ :=
          ((Scheme.Modules.pullbackCongr ha).symm.app N) ≪≫
            ((Scheme.Modules.pullbackComp a i).symm.app N)
        ∀ z : Γ(N₂,⊤), φ z =
          e.inv.app ⊤ (a.pullbackSectionsLE N₂ ⊤ ⊤ a.preimage_top.ge z) := by

  let j := J.subschemeι
  let i := H.subschemeι
  let a : J.subscheme ⟶ H.subscheme := Scheme.IdealSheafData.inclusion hI
  have ha : a ≫ i = j := Scheme.IdealSheafData.inclusion_subschemeι hI
  let : IsClosedImmersion a := inferInstanceAs (IsClosedImmersion (Scheme.IdealSheafData.inclusion hI))
  let : IsAffine J.subscheme := isAffine_of_isAffineHom a
  obtain ⟨φ,hφ,hread,he⟩ := restrict_step N i j a ha
  exact ⟨φ,hφ,hread,hI,he⟩

set_option maxHeartbeats 1200000 in
theorem actual_native_spatial_double_point_reduction
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [IsIntegral X] [IsProper (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
    (N : X.Modules) [N.IsQuasicoherent]
    (q : Spec (.of k) ⟶ X) (hq : q ≫ (X ↘ Spec (.of k)) = 𝟙 _) :
    let J := q.ker^1
    let H := q.ker^2
    let j := J.subschemeι
    let i := H.subschemeι
    let N₂ := (Scheme.Modules.pullback i).obj N
    let N₁ := (Scheme.Modules.pullback j).obj N
    ∃ (φ : Γ(N₂,⊤) → Γ(N₁,⊤)), Function.Surjective φ ∧
      (∀ s : Γ(N,⊤), φ (i.pullbackSectionsLE N ⊤ ⊤ i.preimage_top.ge s) =
        j.pullbackSectionsLE N ⊤ ⊤ j.preimage_top.ge s) ∧
      ∃ h : H ≤ J,
        let a := Scheme.IdealSheafData.inclusion h
        let ha : a ≫ i = j := Scheme.IdealSheafData.inclusion_subschemeι h
        let e : N₁ ≅ (Scheme.Modules.pullback a).obj N₂ :=
          ((Scheme.Modules.pullbackCongr ha).symm.app N) ≪≫
            ((Scheme.Modules.pullbackComp a i).symm.app N)
        ∀ z : Γ(N₂,⊤), φ z =
          e.inv.app ⊤ (a.pullbackSectionsLE N₂ ⊤ ⊤ a.preimage_top.ge z) := by
  let J := q.ker^1
  let H := q.ker^2
  let i := H.subschemeι
  let f := X ↘ Spec (.of k)
  have hI : H ≤ J := by
    apply Scheme.IdealSheafData.le_def.mpr
    intro U
    change (q.ker^2).ideal U ≤ (q.ker^1).ideal U
    rw [pow_two,pow_one,Scheme.IdealSheafData.ideal_mul]
    change q.ker.ideal U * q.ker.ideal U ≤ q.ker.ideal U
    exact Ideal.mul_le_left
  have hTwo := EPI.NativeSpatialMarkedCurveLength.actual_native_smooth_curve_rational_section_spatial_length
    k f q hq 2
  let : IsFinite (i ≫ f) := hTwo.2.1
  let : IsAffine H.subscheme := isAffine_of_isAffineHom (i ≫ f)
  exact restrict_ideal N hI

end
end EPI.NativeSpatialDoubleReduction
