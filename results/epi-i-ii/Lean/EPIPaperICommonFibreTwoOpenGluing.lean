import EPIPaperICommonFibreNormalizationLine
import TauCeti.Algebra.Category.ModuleCat.Sheaf.OpensBasis

/-! I, §7.5. Construct a global morphism from a line by checking a single scaling identity on the overlap of two opens. -/

namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf
open TauCeti.SymmetricAlgebra (homogeneousSubmoduleMapₛₗ)
open scoped TensorProduct AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}} {U : X.Opens} {V T : X.Modules}
    {m : ℕ} (g : Y ⟶ X)


section
/-! A local line map is determined by the image of one frame, compatibly on every smaller open. -/
variable {O W Z : X.Opens}

structure ChartColumn (T V : X.Modules) (U : X.Opens) where
  e : LineFrame T U
  s : Γ(V,U)

namespace ChartColumn

variable (a : ChartColumn T V U)

def linear (i : O ⟶ U) : Γ(T,O) →ₗ[Γ(X,O)] Γ(V,O) :=
  ((a.e.restrict i).synthesis.symm.toLinearMap).smulRight (V.presheaf.map i.op a.s)

theorem linear_on (i : O ⟶ U) (r : Γ(X,O)) :
    a.linear i (r • T.presheaf.map i.op a.e.section₀) =
    r • V.presheaf.map i.op a.s := by
  change (a.e.restrict i).synthesis.symm ((a.e.restrict i).synthesis r) • V.presheaf.map i.op a.s = _
  rw [LinearEquiv.symm_apply_apply]

theorem linear_gen (i : O ⟶ U) :
    a.linear i (T.presheaf.map i.op a.e.section₀) = V.presheaf.map i.op a.s := by
  simpa only [one_smul] using a.linear_on i 1

theorem linear_natural (i : O ⟶ U) (f : W ⟶ O) (x : Γ(T,O)) :
    a.linear (f ≫ i) (T.presheaf.map f.op x) = V.presheaf.map f.op (a.linear i x) := by
  obtain ⟨r,hr⟩ := (a.e.frame O i).surjective x
  change r • T.presheaf.map i.op a.e.section₀ = x at hr
  rw [← hr, a.linear_on i]
  rw [Scheme.Modules.map_smul,Scheme.Modules.map_smul]
  simpa only [op_comp,Functor.map_comp,ConcreteCategory.comp_apply] using
    a.linear_on (f ≫ i) (baseMap f r)

end ChartColumn
end

section
/-! It suffices to check the images on the full overlap of two charts, in one direction. -/
variable {O W Z : X.Opens}

namespace ChartColumn

variable (a : ChartColumn T V U) (b : ChartColumn T V O)

def Agrees : Prop :=
  a.linear (homOfLE (inf_le_left : U ⊓ O ≤ U)) =
  b.linear (homOfLE (inf_le_right : U ⊓ O ≤ O))

theorem agrees_of_smul {r : Γ(X,U ⊓ O)}
    (h : T.presheaf.map (homOfLE (inf_le_left : U ⊓ O ≤ U)).op a.e.section₀ =
      r • T.presheaf.map (homOfLE (inf_le_right : U ⊓ O ≤ O)).op b.e.section₀)
    (q : V.presheaf.map (homOfLE (inf_le_left : U ⊓ O ≤ U)).op a.s =
      r • V.presheaf.map (homOfLE (inf_le_right : U ⊓ O ≤ O)).op b.s) :
    a.Agrees b := by
  apply LinearMap.ext
  intro x
  obtain ⟨c,rfl⟩ := (a.e.frame _ (homOfLE (inf_le_left : U ⊓ O ≤ U))).surjective x
  rw [_root_.map_smul, _root_.map_smul, a.linear_gen, q, h, b.linear_on]

theorem common (h : a.Agrees b) (i : W ⟶ U) (j : W ⟶ O) :
    a.linear i = b.linear j := by
  let f : W ⟶ U ⊓ O := homOfLE (le_inf i.le j.le)
  let l : U ⊓ O ⟶ U := homOfLE inf_le_left
  let r : U ⊓ O ⟶ O := homOfLE inf_le_right
  have z : a.linear l = b.linear r := h
  apply LinearMap.ext
  intro x
  obtain ⟨c,rfl⟩ := (a.e.frame W i).surjective x
  rw [_root_.map_smul, _root_.map_smul]
  congr 1
  rw [Subsingleton.elim i (f ≫ l),Subsingleton.elim j (f ≫ r)]
  have p := a.linear_natural l f (T.presheaf.map l.op a.e.section₀)
  rw [z, ← b.linear_natural r] at p
  simpa only [op_comp,Functor.map_comp,ConcreteCategory.comp_apply] using p

end ChartColumn
end

section
/-! All smaller opens of a two-chart covering form a basis with compatible linear maps. -/
variable {O W Z : X.Opens}

namespace ChartColumn

open TopologicalSpace

abbrev Index (U O : X.Opens) := Σ W : X.Opens, (W ⟶ U) ⊕ (W ⟶ O)

theorem basis (cover : U ⊔ O = ⊤) :
    Opens.IsBasis (Set.range (fun i : Index U O => i.1)) := by
  rw [Opens.isBasis_iff_nbhd]
  intro Z x hx
  have h : x ∈ U ⊔ O := by rw [cover]; exact Set.mem_univ _
  rcases (show x ∈ U ∨ x ∈ O from h) with t|t
  · refine ⟨Z ⊓ U, ⟨⟨Z ⊓ U, Sum.inl (homOfLE inf_le_right)⟩, rfl⟩, ⟨hx,t⟩, inf_le_left⟩
  · refine ⟨Z ⊓ O, ⟨⟨Z ⊓ O, Sum.inr (homOfLE inf_le_right)⟩, rfl⟩, ⟨hx,t⟩, inf_le_left⟩

variable (a : ChartColumn T V U) (b : ChartColumn T V O)

def localMap (i : Index U O) : Γ(T,i.1) →ₗ[Γ(X,i.1)] Γ(V,i.1) :=
  Sum.elim a.linear b.linear i.2

theorem localMap_natural (h : a.Agrees b) {i j : Index U O} (f : i.1 ⟶ j.1) (x : Γ(T,j.1)) :
    a.localMap b i (T.presheaf.map f.op x) = V.presheaf.map f.op (a.localMap b j x) := by
  rcases i with ⟨I,p|p⟩ <;> rcases j with ⟨J,q|q⟩
  · exact a.linear_natural q f x
  · exact (DFunLike.congr_fun (a.common b h p (f ≫ q)) _).trans (b.linear_natural q f x)
  · exact (DFunLike.congr_fun (a.common b h (f ≫ q) p).symm _).trans (a.linear_natural q f x)
  · exact b.linear_natural q f x

end ChartColumn
end

section
/-! Gluing sections with the same transition as the source line gives a genuine sheaf morphism. -/
variable {O W Z : X.Opens}

namespace ChartColumn

variable (a : ChartColumn T V U) (b : ChartColumn T V O)

def glue (cover : U ⊔ O = ⊤) (h : a.Agrees b) : T ⟶ V :=
  TauCeti.SheafOfModules.homOfIsBasis (M:=T) (N:=V) (basis cover) (a.localMap b)
    (a.localMap_natural b h)

theorem glue_app (cover : U ⊔ O = ⊤) (h : a.Agrees b) (i : Index U O) (x : Γ(T,i.1)) :
    (a.glue b cover h).app i.1 x = a.localMap b i x :=
  TauCeti.SheafOfModules.homOfIsBasis_app (M:=T) (N:=V) (basis cover) (a.localMap b)
    (a.localMap_natural b h) i x

theorem exists_hom (cover : U ⊔ O = ⊤) (h : a.Agrees b) :
    ∃ j : T ⟶ V, j.app U a.e.section₀ = a.s ∧ j.app O b.e.section₀ = b.s := by
  refine ⟨a.glue b cover h, ?_, ?_⟩
  · refine (a.glue_app b cover h ⟨U, Sum.inl (𝟙 U)⟩ a.e.section₀).trans ?_
    change a.linear (𝟙 U) a.e.section₀ = a.s
    have e := a.linear_gen (𝟙 U)
    rw [op_id,T.presheaf.map_id,V.presheaf.map_id] at e
    exact e
  · refine (a.glue_app b cover h ⟨O, Sum.inr (𝟙 O)⟩ b.e.section₀).trans ?_
    change b.linear (𝟙 O) b.e.section₀ = b.s
    have e := b.linear_gen (𝟙 O)
    rw [op_id,T.presheaf.map_id,V.presheaf.map_id] at e
    exact e

end ChartColumn
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
