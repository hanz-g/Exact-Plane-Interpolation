import BiranIINativeThreeReesFrame
import BiranIINativeThreeReesKernelPrimitive
import BiranIINativeThreeReesStructureSections
import BiranIINativeThreeOpenHigherVanishing
import BiranIINativeFiniteFramedAffineCoverHigherVanishing
import BiranIISecondRelativeReesProperCore

/-! Actual all H^(q+2) on the literal three-chart origin Rees
Proj, using actual seven affine chart frames and native triple
sum in actual derived Mayer-Vietoris. No numerical or abstract
Čech surrogate. -/
namespace BiranII.NativeThreeReesStructureAcyclic
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.CategoryTheory
open BiranII.NativeThreeReesLaurentFraction BiranII.NativeThreeReesLaurentSections
open BiranII.NativeThreeReesThreeOpenPrimitive
open BiranII.SecondRelativeReesProperCore
open BiranII.NativeThreeOpenHigherVanishing BiranII.NativeFiniteFramedAffineCoverHigherVanishing
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]

theorem actual_native_three_rees_twist_zero_higher (q : ℕ) :
    Subsingleton (Cohomology (O k) (q+2)) := by
  let X := Xr k
  let M := O k
  let F := (SheafOfModules.toSheaf X.ringCatSheaf).obj M
  let U : Fin 3 → X.Opens := S k
  let V := (U 0 ⊓ U 1) ⊓ U 2
  let pi := Proj.toSpecCoeff (grade k)
  let _ : IsProper pi := second_rees_toSpecCoeff_isProper_of_fg
    (origin k) (MvPolynomial.fg_idealOfVars (Fin 3) k)
  let _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian pi
  have hP (i j : Fin 3) : P k i j = U i ⊓ U j := pair_eq k i j
  have hT : T k = V := triple_eq k
  have hAffP (i j : Fin 3) : IsAffineOpen (U i ⊓ U j) := by
    rw [← hP i j]
    exact Proj.isAffineOpen_basicOpen (grade k) _ (denominator_grade k (mP i j)) (posP i j)
  have hAffV : IsAffineOpen V := by
    rw [← hT]
    exact Proj.isAffineOpen_basicOpen (grade k) _ (denominator_grade k mT) posT
  have hU (i : Fin 3) (n : ℕ) : Subsingleton (F.H' (n+1) (U i)) :=
    actual_native_framed_affine_open_higher_zero M (U i) (nativeReesAffineS k i) (nativeReesFrame k _) n
  have hPair (i j : Fin 3) (n : ℕ) : Subsingleton (F.H' (n+1) (U i ⊓ U j)) :=
    actual_native_framed_affine_open_higher_zero M (U i ⊓ U j) (hAffP i j) (nativeReesFrame k _) n
  have hTriple (n : ℕ) : Subsingleton (F.H' (n+1) V) :=
    actual_native_framed_affine_open_higher_zero M V hAffV (nativeReesFrame k _) n
  have hSplit (s : F.obj.obj (op V)) :
      ∃ (a : F.obj.obj (op (U 0 ⊓ U 1))) (b : F.obj.obj (op (U 0 ⊓ U 2)))
        (c : F.obj.obj (op (U 1 ⊓ U 2))),
        F.obj.map (homOfLE (inf_le_left : V ≤ U 0 ⊓ U 1)).op a +
          F.obj.map (homOfLE (le_inf (inf_le_left.trans inf_le_left) inf_le_right : V ≤ U 0 ⊓ U 2)).op b +
          F.obj.map (homOfLE (le_inf (inf_le_left.trans inf_le_right) inf_le_right : V ≤ U 1 ⊓ U 2)).op c = s := by
    let j : T k ⟶ V := homOfLE hT.le
    let _ : IsIso j := homOfLE_isIso_of_eq _ hT
    let r₀₁ : U 0 ⊓ U 1 ⟶ P k 0 1 := homOfLE (hP 0 1).ge
    let r₀₂ : U 0 ⊓ U 2 ⟶ P k 0 2 := homOfLE (hP 0 2).ge
    let r₁₂ : U 1 ⊓ U 2 ⟶ P k 1 2 := homOfLE (hP 1 2).ge
    let l₀₁ : V ⟶ U 0 ⊓ U 1 := homOfLE inf_le_left
    let l₀₂ : V ⟶ U 0 ⊓ U 2 := homOfLE (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
    let l₁₂ : V ⟶ U 1 ⊓ U 2 := homOfLE (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
    change Γ(M,V) at s
    obtain ⟨a,b,c,h⟩ := actual_rees_triple_sum k (M.presheaf.map j.op s)
    refine ⟨M.presheaf.map r₀₁.op a,M.presheaf.map r₀₂.op b,M.presheaf.map r₁₂.op c,?_⟩
    change M.presheaf.map l₀₁.op (M.presheaf.map r₀₁.op a) +
      M.presheaf.map l₀₂.op (M.presheaf.map r₀₂.op b) +
      M.presheaf.map l₁₂.op (M.presheaf.map r₁₂.op c) = s
    apply (ConcreteCategory.bijective_of_isIso (M.presheaf.map j.op)).injective
    rw [map_add,map_add,native_res_comp k j l₀₁,native_res_comp k (j ≫ l₀₁) r₀₁,
      native_res_comp k j l₀₂,native_res_comp k (j ≫ l₀₂) r₀₂,
      native_res_comp k j l₁₂,native_res_comp k (j ≫ l₁₂) r₁₂]
    have h₀₁ : (j ≫ l₀₁) ≫ r₀₁ = homOfLE (triple_pair k 0 1) := Subsingleton.elim _ _
    have h₀₂ : (j ≫ l₀₂) ≫ r₀₂ = homOfLE (triple_pair k 0 2) := Subsingleton.elim _ _
    have h₁₂ : (j ≫ l₁₂) ≫ r₁₂ = homOfLE (triple_pair k 1 2) := Subsingleton.elim _ _
    rw [h₀₁,h₀₂,h₁₂]
    exact h
  have hCov : (⨆ i : Fin 3, U i) = ⊤ :=
    BiranII.NativeThreeReesStructureSections.native_three_rees_cover k
  have hTop : (U 0 ⊔ U 1) ⊔ U 2 = ⊤ := by
    apply top_unique
    intro x _
    have hx : x ∈ ⨆ i : Fin 3, U i := hCov.symm ▸ Opens.mem_top x
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hx
    fin_cases i
    · exact Opens.mem_sup.mpr (Or.inl (Opens.mem_sup.mpr (Or.inl hi)))
    · exact Opens.mem_sup.mpr (Or.inl (Opens.mem_sup.mpr (Or.inr hi)))
    · exact Opens.mem_sup.mpr (Or.inr hi)
  have hZ := actual_native_three_open_higher_zero_of_triple_sum F (U 0) (U 1) (U 2)
    (hU 0) (hU 1) (hU 2) (hPair 0 1) (hPair 0 2) (hPair 1 2) hTriple hSplit q
  rw [hTop] at hZ
  change Subsingleton (F.H.{u} (q+2))
  exact (F.subsingleton_H_iff_subsingleton_H' (q+2) isTerminalTop).mpr hZ


end
end BiranII.NativeThreeReesStructureAcyclic
