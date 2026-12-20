import Paper.Exact.ChoiTest
import Paper.Exact.Terminal

/-!
# Bilinear Kraus amplitudes for a physical two-slot circuit

The first name is retained as part of the Kraus index. This permits the
two causal tests to be applied separately before recombining the sectors.
-/

noncomputable section
namespace QuantumSwitch.Paper.Exact

open QIT QuantumSwitch.Circuit Function
open scoped Matrix ComplexConjugate

variable {S : Type} [DecidableEq S] {i j : S}

def putPair (i j : S) (X Y : Q) (s : S) : Q :=
  if s = i then X else if s = j then Y else 1

@[simp] theorem putPair_left (i j : S) (X Y : Q) : putPair i j X Y i = X := by
  simp [putPair]

theorem putPair_right (h : i ≠ j) (X Y : Q) : putPair i j X Y j = Y := by
  simp [putPair, Ne.symm h]

private theorem update_left (i j : S) (X Y A : Q) :
    update (putPair i j X Y) i A = putPair i j A Y := by
  funext s
  by_cases h : s = i
  · subst s; simp
  · simp [putPair, h]

private theorem update_right (h : i ≠ j) (X Y A : Q) :
    update (putPair i j X Y) j A = putPair i j X A := by
  funext s
  by_cases hs : s = j
  · subst s; simp [putPair_right h]
  · simp [putPair, hs]

def pairForm {G : (S → Q) → P} (h : i ≠ j) (hG : SlotLinear {i, j} G) : Form P :=
  LinearMap.mk₂ ℂ (fun X Y => G (putPair i j X Y))
    (by
      intro X X' Y
      simpa only [update_left] using hG.add i (by simp) (putPair i j 1 Y) X X')
    (by
      intro z X Y
      simpa only [update_left] using hG.smul i (by simp) (putPair i j 1 Y) z X)
    (by
      intro X Y Y'
      simpa only [update_right h] using hG.add j (by simp) (putPair i j X 1) Y Y')
    (by
      intro z X Y
      simpa only [update_right h] using hG.smul j (by simp) (putPair i j X 1) z Y)

@[simp] theorem pairForm_apply {G : (S → Q) → P} (h : i ≠ j)
    (hG : SlotLinear {i, j} G) (X Y : Q) :
    pairForm h hG X Y = G (putPair i j X Y) := rfl

theorem energy_trace (G : Form P) (p t : Bit) (X Y : Q) :
    energy G p t X Y = (ad (G X Y) (Matrix.single (p,t) (p,t) 1)).trace := by
  rw [ad_apply, Matrix.trace_mul_cycle, Matrix.trace_mul_comm, Matrix.trace_single_mul,
    one_smul, Matrix.mul_apply, Fintype.sum_prod_type]
  rfl

theorem gram_E (i j : Bit) : (E j i)ᴴ * E j i = E i i := by
  simp [E, Matrix.conjTranspose_single]

abbrev QubitCircuit (Ω : Finset S) :=
  Circuit (homPorts S (Register.dim 2)) (Register.dim 2).controlled (Register.dim 2).controlled Ω

variable (c : QubitCircuit {i,j})

theorem first_forms (h : i ≠ j) (r : S) :
    ∃ K : Register, ∃ G : K → Form P, ∀ X Y : Q,
      ∑ k, ad (G k X Y) = c.runFirst r (fun s => ad (putPair i j X Y s)) := by
  obtain ⟨K, D, hD, hm⟩ := c.runFirst_kraus r
  refine ⟨K, fun k => pairForm h (hD k), ?_⟩
  intro X Y
  rw [sum_ad, hm]
  rfl

private theorem first_energy {K : Register} (G : K → Form P) (r : S)
    (hG : ∀ X Y : Q, ∑ k, ad (G k X Y) =
      c.runFirst r (fun s => ad (putPair i j X Y s))) (p t : Bit) (X Y : Q) :
    (∑ k, energy (G k) p t X Y) =
      (c.runFirst r (fun s => ad (putPair i j X Y s)) (Matrix.single (p,t) (p,t) 1)).trace := by
  rw [← hG, LinearMap.sum_apply, Matrix.trace_sum]
  simp only [energy_trace]

theorem orderA_zero (h : i ≠ j) {K : Register} (G : K → Form P)
    (hG : ∀ X Y : Q, ∑ k, ad (G k X Y) =
      c.runFirst i (fun s => ad (putPair i j X Y s))) :
    ∑ k, testA (G k) = 0 := by
  apply causalA
  intro p t a b d e e'
  rw [first_energy c G i hG, first_energy c G i hG]
  apply trace_first_last c i j (by simp)
  · simp
  · simp [putPair_right h, gram_E]

theorem orderB_zero (h : i ≠ j) {K : Register} (G : K → Form P)
    (hG : ∀ X Y : Q, ∑ k, ad (G k X Y) =
      c.runFirst j (fun s => ad (putPair i j X Y s))) :
    ∑ k, testB (G k) = 0 := by
  apply causalB
  intro p t a b b' d e
  rw [first_energy c G j hG, first_energy c G j hG]
  apply trace_first_last c j i (by simp [or_comm])
  · simp [putPair_right h]
  · simp [gram_E]

/-- Causal decomposition of any one-call-per-channel adaptive circuit.
The decomposition is fixed for all (including nonphysical) operator inputs. -/
theorem two_slot (h : i ≠ j) :
    ∃ K : Register, ∃ G : K → Form P, ∃ A : K → Bool,
      (∀ X Y : Q, ∑ k, ad (G k X Y) = c.run (fun s => ad (putPair i j X Y s))) ∧
      ∑ k, (if A k then testA (G k) else testB (G k)) = 0 := by
  obtain ⟨I, G, hG⟩ := first_forms c h i
  obtain ⟨J, H, hH⟩ := first_forms c h j
  refine ⟨Register.of (I ⊕ J), Sum.elim G H,
    Sum.elim (fun _ => true) (fun _ => false), ?_, ?_⟩
  · intro X Y
    have e := c.sum_runFirst (fun s => ad (putPair i j X Y s)) (by simp)
    rw [Finset.sum_insert (by simp [h]), Finset.sum_singleton] at e
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hG, hH]
    exact e
  · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Bool.false_eq_true, ite_false, ite_true, orderA_zero c h G hG, orderB_zero c h H hH,
      add_zero]

end QuantumSwitch.Paper.Exact
