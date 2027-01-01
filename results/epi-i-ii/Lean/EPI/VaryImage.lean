import EPI.VaryCross

/-! The two branches above each marked point give ten evaluation constraints even when all eleven extra pairings are released. At degree six these force a nonzero implicit equation. -/
namespace EPI.Incidence.Coble.Deform
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge BiranII EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {K L S : Type*} [Field K] [Field L] [CommRing S] {π : Place S K L}
variable {x : Point K} {x' : Point L} {e : FieldOfDefinition →+* K}
variable {f p q j : R K} {f' p' q' j' : R L} {m n d : ℕ}


theorem paired (o : Marked.Open x) (s : Unpaired x) (i : Node) :
    Image.atPair x (branch x (i,false)) =
      Image.ratio x i • Image.atPair x (branch x (i,true)) := by
  cases i with
  | none =>
    change Marked.triple x 0 1 = x 0 • Marked.triple x 1 0
    rw [(Marked.endpoints x).1,(Marked.endpoints x).2]
    funext j
    fin_cases j <;> simp
  | some i =>
    have z := (same o s i).2.2
    let a := Term.atPoint x (Marked.Y (Marked.left i))
    let b := Term.atPoint x (Marked.Y (Marked.right i))
    have j (c : Marked.E) : Marked.onLine x (Term.atPoint x c) 1 =
        Term.atPoint x (Marked.Y c) := congrFun (Marked.evaluate x c) 1
    rw [j,j] at z
    have h := congrArg (fun t : Fin 3 → K => b⁻¹ • t) z
    rw [inv_smul_smul₀ (show b ≠ 0 from (o.chart i).2),smul_smul,mul_comm,
      ← div_eq_mul_inv] at h
    exact h

theorem image_bound (o : Marked.Open x) (s : Unpaired x) (d : ℕ) :
    LinearMap.range (Image.restrict x d) ≤ Image.matched x d := by
  rintro _ ⟨p,rfl⟩
  rw [Image.match_iff]
  intro i
  change eval _ (pull x p.val) = _ * eval _ (pull x p.val)
  have t : p.val.IsHomogeneous d := p.property
  rw [pull_at,pull_at,paired o s,t.eval_smul]

theorem implicit_equation (o : Marked.Open x) (s : Unpaired x) :
    ∃ p : H 3 K, Equation x p := by
  have h := (Image.restrict x 6).finrank_range_add_finrank_ker
  have l := Submodule.finrank_mono (image_bound o s 6)
  have r := matched_dimension o (d:=6) (by decide)
  rw [plane_size] at h
  have t : LinearMap.ker (Image.restrict x 6) ≠ ⊥ := by
    intro t
    rw [t,finrank_bot] at h
    omega
  obtain ⟨p,v,c⟩ := (Submodule.ne_bot_iff _).mp t
  exact ⟨p.val,p.property,fun e => c (Subtype.ext e),
    congrArg Subtype.val (LinearMap.mem_ker.mp v)⟩

end
end EPI.Incidence.Coble.Deform
