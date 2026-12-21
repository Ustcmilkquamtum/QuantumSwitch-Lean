import Accuracy.Optimal.Moderate.Passage
import Accuracy.Lower.Frame.ReplaceMap
import Accuracy.Lower.Frame.Rows

/-!
# Keeping one physical substitution through a private prefix

Each entry on the two sides is the same superposition of input
histories, with one prescribed replacement of a future oracle. In
particular the incoming histories need not be product states.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function

variable {k n : ℕ} {M : Machine k n} {C : Protocol k n} {E : Ensemble M C}
variable {A B : Type} {s t : Fin n} {m r : ℕ}

variable {b : Base (Wire k) (Private k) n} {K : Oracle k}
  {u v : State C} {D : Fin n → Geometry k}

def changeRef (C : Protocol k n) (N : CMatrix (Fin k)) : Module.End ℂ (State C) where
  toFun u p := ∑ a, N p.1 a * u (a,p.2)
  map_add' _ _ := by funext p; simp [mul_add,Finset.sum_add_distrib]
  map_smul' _ _ := by funext p; simp [Finset.mul_sum,mul_left_comm]

theorem changeRef_atom (L : Fills k n) (x : Sys k) (j : Fin k) (N : CMatrix (Fin k)) :
    changeRef C N (atom C L j x) = ∑ a, N a j • atom C L a x := by
  funext ⟨r,h,z⟩
  simp [changeRef,atom,mul_ite]

theorem replacement_reference (h : (u,v) ∈ replacement C (Fin k) b s K)
    (N : CMatrix (Fin k)) :
    (changeRef C N u,changeRef C N v) ∈ replacement C (Fin k) b s K := by
  change (changeRef C N (u,v).1,changeRef C N (u,v).2) ∈ _
  generalize (u,v) = z at *
  induction h using Submodule.span_induction with
  | mem z hz =>
    rcases hz with ⟨L,hL,j,x,rfl⟩
    simp only [changeRef_atom]
    rw [pair_sum]
    exact Submodule.sum_mem _ (fun a _ =>
      Submodule.smul_mem _ (N a j) (replacement_atom hL a x K))
  | zero => simp; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb =>
    simp only [Prod.fst_add,Prod.snd_add,map_add]
    exact Submodule.add_mem _ ha hb
  | smul a _ _ ha =>
    simp only [Prod.smul_fst,Prod.smul_snd,map_smul]
    exact Submodule.smul_mem _ a ha

def Twins (b : Base (Wire k) (Private k) n) (s : Fin n) (K : Oracle k)
    (U V : Batch C A) : Prop := ∀ x a, (entry U x a,entry V x a) ∈ replacement C (Fin k) b s K

variable {U V : Batch C A}

theorem Twins.before (h : Twins b s K U V) : Before b s V :=
  fun x a => replacement_before (h x a)

theorem Twins.stageX [Fintype A] (h : Twins b s K U V) (i : Fin n)
    (N : Matrix (Fin k × B) (Fin k × A) ℂ) :
    Twins b s K (Moderate.stageX i N U) (Moderate.stageX i N V) := by
  intro x a
  rw [stageX_entry,stageX_entry,pair_sum]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (h _ _)

variable [NeZero k]

theorem Twins.read (h : Twins b s K U V) (ht : t < s) (G : Geometry k) (f : Flag) :
    Twins b s K (readSlot C t G f U) (readSlot C t G f V) := by
  intro x a
  rw [readSlot_entry,readSlot_entry]
  exact replacement_touch (h _ _) ht _

theorem Twins.scan (M : Machine k n) (D : Fin n → Geometry k)
    (h : (u,v) ∈ replacement C (Fin k) b s K) (l : List (Fin n)) (hl : ∀ t ∈ l, t < s)
    (i : (Ensemble.scan M C D l).Index) :
    Twins b s K ((Ensemble.scan M C D l).vector i u) ((Ensemble.scan M C D l).vector i v) := by
  induction l with
  | nil =>
    revert i
    rw [Ensemble.scan]
    intro i x a
    by_cases he : x = 0 ∧ a = M.initial
    · have e (w : State C) : entry ((Ensemble.seed M C).vector i w) x a = w := by
        funext p; simp [entry,he]
      rw [e,e]
      exact h
    · have e (w : State C) : entry ((Ensemble.seed M C).vector i w) x a = 0 := by
        funext p; simp [entry,he]
      rw [e,e]
      exact Submodule.zero_mem _
  | cons t l ih =>
    revert i
    rw [Ensemble.scan]
    intro i
    dsimp only [Ensemble.advance] at i ⊢
    obtain ⟨j,f,r⟩ := i
    exact ((ih (fun r hr => hl _ (List.mem_cons_of_mem _ hr)) j).read
      (hl _ (by simp)) _ f).stageX t _

end QuantumSwitch.Accuracy.Optimal.Moderate
