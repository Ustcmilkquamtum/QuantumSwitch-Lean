import Accuracy.Lower.Encoded.Attempt
import Accuracy.Lower.Encoded.Binomial

/-! # A query that either appends one Choi state or returns the input -/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare.Encoded

open Matrix QIT
open scoped Kronecker

variable {X Y : Register} {P : Probability} {k : ℕ} [NeZero k]
    {S : Type} [DecidableEq S] {Ω : Finset S}

abbrev withPort (k : ℕ) (X : Register) := X.tensor (.of (Index k))
abbrev withBank (k m : ℕ) (X : Register) := X.tensor (.of (Words m (Index k)))

theorem drop_port (ρ : CMatrix X) :
    (Channel.traceOutRight X (Index k)).map (ρ ⊗ₖ (pair k).matrix) = ρ := by
  change partialTraceB (Matrix.kronecker ρ (pair k).matrix) = _
  rw [partialTraceB_kronecker,State.trace_eq_one,matrixScale_one]

theorem try_once (h₀ : 0 < P.p) (h : P.p ≤ 1/4) (l : Bit) (s : S) (hs : s ∉ Ω)
    (x : X) (yes : Driver k (withPort k X) Y Ω) (no : Driver k X Y Ω) :
    ∃ c : Driver k X Y (insert s Ω), ∀ (F : S → Box k) (A : Active k),
      F s = oracle P l A → ∀ ρ : CMatrix X, c.run (fill F) ρ =
        (P.p:ℂ) • yes.run (fill F) (ρ ⊗ₖ (Port.choiState A).matrix) +
        ((1-P.p:ℝ):ℂ) • no.run (fill F) ρ := by
  let stop := no.pre (X := withPort k X) (Channel.traceOutRight X (Index k))
  let node := (attempt P k X).node h₀ h (x,0,0) l s hs
    (fun b => if b then yes else stop)
  refine ⟨node.pre (X := X) (Program.append X (pair k)),?_⟩
  intro F A he ρ
  rw [Circuit.run_pre,LinearMap.comp_apply,Program.append_map]
  unfold node
  rw [Tap.run_node _ _ _ _ _ _ _ _ F A he]
  simp only [ite_true,Bool.false_eq_true,ite_false,Matrix.kronecker,attempt_success,attempt_fail,
    map_smul,stop,Circuit.run_pre,LinearMap.comp_apply,drop_port]

def stackBank (X : Register) (k m : ℕ) :
    withBank k m (withPort k X) ≃ withBank k (m+1) X :=
  (Equiv.prodAssoc X (Index k) (Words m (Index k))).trans
    (Equiv.prodCongr (Equiv.refl X) (Fin.consEquiv (fun _ : Fin (m+1) => Index k)))

omit [NeZero k] in
theorem stackBank_state (m : ℕ) (σ : State (Index k)) (ρ : CMatrix X) :
    (Channel.reindex (stackBank X k m)).map
      ((ρ ⊗ₖ σ.matrix) ⊗ₖ (Words.productState σ m).matrix) =
        ρ ⊗ₖ (Words.productState σ (m+1)).matrix := by
  rw [Wires.reindex_map]
  ext ⟨x,i⟩ ⟨y,j⟩
  change ρ x y * σ.matrix (i 0) (j 0) *
      (Words.productState σ m).matrix (Fin.tail i) (Fin.tail j) =
    ρ x y * (Words.productState σ (m+1)).matrix i j
  rw [Words.productState_entry,Words.productState_entry,Fin.prod_univ_succ,mul_assoc]
  rfl

omit [NeZero k] in
theorem empty_state (σ τ : State (Index k)) :
    Words.productState σ 0 = Words.productState τ 0 := by
  apply State.ext
  ext x y
  simp [Words.productState_entry]

end QuantumSwitch.Accuracy.Lower.Rare.Encoded
