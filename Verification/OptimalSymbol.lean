import Accuracy.Optimal.Moments.Extra.Symbol
import Verification.Audit

/-! # The operator-norm estimate at order 4m in Lemma S5.12 -/

open QIT Matrix MeasureTheory QuantumSwitch QuantumSwitch.Gaussian QuantumSwitch.Accuracy
open Lower Lower.Frame Optimal Optimal.Shared Optimal.Moments
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 600000

/- In the convention of the note, A_{ij} = K_{1j,0i}. -/
example {k : ℕ} (x : Sample k) (i j : Fin k) :
    outcome 0 1 false x i j =
      ∑ a, conj (x (a,(1,j))) * x (a,(0,i)) :=
  (outcome_entry 0 1 false x i j).trans (collectiveK_entry x (1,j) (0,i))

/- Select a common coefficient space before choosing the orientation,
the order and the index convention. The measure is the original
Gaussian law and the weight is the measured squared norm. -/
example (A : ℝ) (ha : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {k q : ℕ} [NeZero k], 1 ≤ load q k →
      ∀ r : ℝ, 0 ≤ r → r ≤ 1/Real.sqrt (k*load q k) →
      ∀ P : Chain k q, weight P.start ≤ 1 → P.Controlled A →
      ∀ D : P.Split, (∀ t, (D.slot t).Local A r) → ∀ s : Fin (q+1),
      ∃ (L : Layers) (a : L.Rows (Data k)) (ξ : Packed L k s.val (P.X s)),
        Tracks a (P.fieldAt s) ξ ∧
        ∀ c e : Bit, c ≠ e → ∀ rev : Bool, ∀ m : ℕ, 1 ≤ m → m ≤ k →
          Integrable (fun x => ‖outcome c e rev x‖^(4*m) * weight (observed ξ x))
            (standard (Data k × Data k)) ∧
          (∫ x, ‖outcome c e rev x‖^(4*m) * weight (observed ξ x)
            ∂standard (Data k × Data k)) ≤ (C*k*Real.sqrt (load q k))^(4*m) := by
  refine ⟨symbolRate A,symbolRate_pos ha,?_⟩
  intro k q hk hl r hn hr P hp hc D hd s
  have h : Chain.DataBounds D A r := ⟨ha,hl,hn,hr,hp,hc,hd⟩
  obtain ⟨L,a,ξ,ht,hm⟩ := h.word_symbol_moment s
  refine ⟨L,a,ξ,ht,?_⟩
  intro c e hne rev m hp' hm'
  have hcost := hm c e hne rev m hp' hm'
  exact ⟨hcost.int,hcost.bound⟩

run_cmd do
  for n in [``high_log_bound, ``continuous_symbol, ``Panel.power_bound,
    ``VisibleFit.fee_charge, ``VisibleFit.symbol_charge, ``symbolRate_pos,
    ``symbol_scale, ``VisibleFit.symbol_moment, ``Chain.DataBounds.word_symbol_moment] do
    Verification.checkTheorem n
