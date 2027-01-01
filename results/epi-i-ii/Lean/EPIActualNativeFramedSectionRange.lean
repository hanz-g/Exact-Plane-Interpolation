import TauCeti.AlgebraicGeometry.Modules.GlobalSections

/-! Compare actual framed native maps to a single common ambient
module. Equal principal coefficient ideals give equality of actual
section ranges, not a declaration equating image ideals to pullbacks. -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPI.ActualNativeFramedRange
universe u
variable {X : Scheme.{u}}
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

private theorem framed_app_read {A C : X.Modules}
    (f : A ⟶ C) (eA : O X ≅ A) (eC : O X ≅ C)
    (a : Γ(X,⊤)) (h : eA.hom ≫ f = (O X).globalSectionsSmul a ≫ eC.hom)
    (r : Γ(X,⊤)) :
    f.app ⊤ (eA.hom.app ⊤ r) = eC.hom.app ⊤ (a*r) := by
  have h' := congrArg (fun z : O X ⟶ C => Scheme.Modules.Hom.app (X := X) z ⊤ r) h
  rw [Scheme.Modules.Hom.comp_app,Scheme.Modules.Hom.comp_app] at h'
  change f.app ⊤ (eA.hom.app ⊤ r) =
    eC.hom.app ⊤ (Scheme.Modules.Hom.app (X := X) ((O X).globalSectionsSmul a) ⊤ r) at h'
  exact h'.trans (congrArg (eC.hom.app ⊤).hom (globalSectionsSmul_app_top_apply (O X) a r))

theorem native_framed_app_injective {A C : X.Modules}
    (f : A ⟶ C) (eA : O X ≅ A) (eC : O X ≅ C) (a : Γ(X,⊤))
    (h : eA.hom ≫ f = (O X).globalSectionsSmul a ≫ eC.hom)
    (ha : IsRegular a) :
    Function.Injective (f.app ⊤) := by
  have hs : Function.Surjective (fun r : Γ(X,⊤) => eA.hom.app ⊤ r) :=
    (ConcreteCategory.bijective_of_isIso (eA.hom.app ⊤)).2
  have hc : Function.Injective (fun r : Γ(X,⊤) => eC.hom.app ⊤ r) :=
    (ConcreteCategory.bijective_of_isIso (eC.hom.app ⊤)).1
  intro s t he
  obtain ⟨b,rfl⟩ := hs s
  obtain ⟨c,rfl⟩ := hs t
  rw [framed_app_read f eA eC a h b,framed_app_read f eA eC a h c] at he
  exact congrArg (fun r : Γ(X,⊤) => eA.hom.app ⊤ r) (ha.left (hc he))

theorem native_framed_app_range_congr {A B C : X.Modules}
    (f : A ⟶ C) (g : B ⟶ C) (eA : O X ≅ A) (eB : O X ≅ B) (eC : O X ≅ C)
    (a b : Γ(X,⊤))
    (hf : eA.hom ≫ f = (O X).globalSectionsSmul a ≫ eC.hom)
    (hg : eB.hom ≫ g = (O X).globalSectionsSmul b ≫ eC.hom)
    (h : Ideal.span ({a} : Set Γ(X,⊤)) = Ideal.span ({b} : Set Γ(X,⊤))) :
    Set.range (f.app ⊤) = Set.range (g.app ⊤) := by
  have hRange {D : X.Modules} (d : D ⟶ C) (eD : O X ≅ D) (c : Γ(X,⊤))
      (hd : eD.hom ≫ d = (O X).globalSectionsSmul c ≫ eC.hom) :
      Set.range (d.app ⊤) = (fun r : Γ(X,⊤) => eC.hom.app ⊤ r) '' (Ideal.span ({c} : Set Γ(X,⊤)) : Set Γ(X,⊤)) := by
    have hs : Function.Surjective (fun r : Γ(X,⊤) => eD.hom.app ⊤ r) :=
      (ConcreteCategory.bijective_of_isIso (eD.hom.app ⊤)).2
    ext z
    constructor
    · rintro ⟨t,rfl⟩
      obtain ⟨r,rfl⟩ := hs t
      have hm : c*r ∈ Ideal.span ({c} : Set Γ(X,⊤)) :=
        Ideal.mem_span_singleton'.mpr ⟨r,mul_comm r c⟩
      exact ⟨c*r,hm,(framed_app_read d eD eC c hd r).symm⟩
    · rintro ⟨v,hv,rfl⟩
      have hvr : ∃ r : Γ(X,⊤), r*c = v := Ideal.mem_span_singleton'.mp hv
      obtain ⟨r,hr⟩ := hvr
      exact ⟨eD.hom.app ⊤ r, (framed_app_read d eD eC c hd r).trans
        (congrArg (eC.hom.app ⊤).hom ((mul_comm c r).trans hr))⟩
  exact (hRange f eA a hf).trans
    ((congrArg (fun D : Ideal Γ(X,⊤) => (fun r : Γ(X,⊤) => eC.hom.app ⊤ r) '' (D : Set Γ(X,⊤))) h).trans
      (hRange g eB b hg).symm)

end EPI.ActualNativeFramedRange
