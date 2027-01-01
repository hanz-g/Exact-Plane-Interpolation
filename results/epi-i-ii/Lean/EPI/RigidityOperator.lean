import EPI.RigidityLinear

/-! The operator on bounded coefficients and the corresponding plane and marked-jet rows. -/
namespace EPI.Incidence.Coble.Rigidity
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge EPIShared.ActualAtSitesMatrix
variable {K L : Type*} [Field K] [Field L] {A B T : Type*} [CommRing A] [CommRing B] [CommRing T]
variable {x : Point K} {e : FieldOfDefinition →+* K} {v : Ten → K × K}
variable {f p q j : R K} {m n d : ℕ} {u : Fin 2 → K} {F : H 3 K}
variable {P : Bin A} {h : A} {U : Fin 2 → A}
variable {w r g : Levels → R K} {ι : Type*} {l : ι → ℕ}
variable {b c : Data A} {s : Data K} {t : Data L}
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {π : Place T K L} {arc : Arc π} {σ : PowerSeries K →+* L} {φ : K →+* L}
variable {y : Input → PowerSeries K} {a : Div} {h₀ : K} {p₀ : K × K}
variable {z z' : Cols → K}

def operator (s : Data K) (h : K) : (Cols → K) →ₗ[K] (Targets → K) where
  toFun := system s h
  map_add' a b := by
    funext i
    rcases i with ⟨i,r⟩|r
    · have p (c : Cols → K) : system s h c (.inl ⟨i,r⟩) =
          jetMap s.sites (Seam.layer (i.val+1) 0) (inputs K c i.succ) r :=
        congrFun (test_formula _ _ _) _
      simp only [Pi.add_apply,p,map_add]
    exact congrFun (map_add ((readRows Seam.sizes).comp (relations s h)) a b) r
  map_smul' c a := by
    funext i
    rcases i with ⟨i,r⟩|r
    · have p (b : Cols → K) : system s h b (.inl ⟨i,r⟩) =
          jetMap s.sites (Seam.layer (i.val+1) 0) (inputs K b i.succ) r :=
        congrFun (test_formula _ _ _) _
      simp only [Pi.smul_apply,p,map_smul,RingHom.id_apply]
    exact congrFun (map_smul ((readRows Seam.sizes).comp (relations s h)) c a) r

theorem earlier (s : Data K) (h : K) (z : Cols → K) (i : Fin 11) (k : PieceRows i) :
    operator s h z (.inl ⟨i,k⟩) = jetMap s.sites (Seam.layer (i.val+1) 0) (stack z i.succ) k :=
  congrFun (test_formula _ _ _) _

theorem near (s : Data K) (h : K) (z : Cols → K) (r : Row Seam.sizes) :
    operator s h z (.inr r) = extract Seam.sizes ((freeze s z).rows h) r := rfl

theorem degrees (z : Cols → K) (i : Levels) : (stack z i).totalDegree ≤ 6*i.val+1 := by
  refine Fin.cases ?_ (fun i => ?_) i
  · apply (totalDegree_add _ _).trans
    apply max_le
    · exact (totalDegree_mul _ _).trans (by simp)
    simp
  simp only [stack,Fin.cases_succ]
  exact unpack_le (n:=6*(i.val+1)+1) _

theorem layered (q : operator s h₀ z = 0) (i : Levels) :
    stack z i ∈ sections s.sites (Seam.layer i.val 0) := by
  apply mem_sections.mpr
  refine ⟨by simpa only [Seam.layer,systemClass,Int.toNat_natCast] using degrees z i,?_⟩
  refine Fin.cases ?_ (fun i => ?_) i
  · intro j
    simp [Seam.layer,systemClass,ordersOf]
  apply (jet_ideal (a:=Seam.layer (i.val+1) 0) _).mp
  funext k
  rw [← earlier s h₀ z i k,q]
  rfl

end
end EPI.Incidence.Coble.Rigidity
