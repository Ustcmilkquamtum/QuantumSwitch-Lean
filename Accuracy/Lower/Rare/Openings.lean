import Accuracy.Lower.Rare.Substitution
import Paper.Lower.Pattern.Open

/-!
# The three Bell bras and their common vacancy register

For control one the physical A and B positions exchange their roles
in the Bell chain. The private records still use the same ordering.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare

open Matrix QIT
open QuantumSwitch.Accuracy.Lower.Frame (Pair bell)
open QuantumSwitch.Paper.Lower.Pattern (pair pair_swap pair_right pair_last reinsert)

variable {k n r : ℕ} [NeZero k]

def abEntry (b : Bit) (i : Fin r) (u v x : Fin k) : Variable k r :=
  if b = 0 then ((x,i),u) else ((v,i),x)

def baEntry (b : Bit) (j : Fin r) (u v x : Fin k) : Variable k r :=
  if b = 0 then ((v,j),x) else ((x,j),u)

def inputPair (b : Bit) (u v x : Fin k) : Emission k :=
  if b = 0 then (replace,u,x) else (replace,x,v)

def outputPair (b : Bit) (u v x : Fin k) : Emission k :=
  if b = 0 then (replace,x,v) else (replace,u,x)

omit [NeZero k] in
theorem ab_index (b : Bit) (i : Fin r) (u v x : Fin k) :
    (abEntry b i u v x).1.2 = i := by unfold abEntry; split <;> rfl

omit [NeZero k] in
theorem ba_index (b : Bit) (j : Fin r) (u v x : Fin k) :
    (baEntry b j u v x).1.2 = j := by unfold baEntry; split <;> rfl

omit [NeZero k] in
theorem ab_replace (b : Bit) (i : Fin r) (u v x : Fin k) :
    replacement (abEntry b i u v x) = inputPair b u v x := by
  unfold abEntry inputPair
  split <;> rfl

omit [NeZero k] in
theorem ba_replace (b : Bit) (j : Fin r) (u v x : Fin k) :
    replacement (baEntry b j u v x) = outputPair b u v x := by
  unfold baEntry outputPair
  split <;> rfl

variable (C : Protocol k n)

def hole (b : Bit) (s t : Fin n) (w : Vector C) (z : Log C) : ℂ :=
  if z.1 s = choices k ∧ z.1 t = choices k then
    bell k ^ 3 * ∑ u, ∑ v, ∑ x : Fin k,
      w ((pair s t z.1 (inputPair b u v x) (outputPair b u v x),z.2),u,v)
  else 0

theorem hole_flip {s t : Fin n} (hst : s ≠ t) (w : Vector C) :
    hole C 1 s t w = hole C 0 t s w := by
  funext z
  simp only [hole,pair_swap hst,inputPair,outputPair,one_ne_zero,ite_false,ite_true,and_comm]

theorem hole_at (b : Bit) {s t : Fin n} (hst : s ≠ t) (w : Vector C) (z : Log C) :
    hole C b s t w (pair s t z.1 (choices k) (choices k),z.2) =
      bell k ^ 3 * ∑ u, ∑ v, ∑ x : Fin k,
        w ((pair s t z.1 (inputPair b u v x) (outputPair b u v x),z.2),u,v) := by
  simp [hole,pair_right hst]

namespace Experiment

variable [NeZero r] (G : Experiment k r n) (b : Bit) (z : Log C)
    {s t : Fin n} (i j : Fin r)

/-- Summand before the three data indices are contracted. -/
def term (s t : Fin n) (u v x : Fin k) : ℂ :=
  bell k * G.inserted C z (abEntry b i u v x) (baEntry b j u v x) s t
    (display (b,both,both) v) (display (b,both,neither) u)

omit [NeZero r] in
theorem term_zero (hst : s ≠ t) (hf : ¬ (z.1 s = G.N.embedding i ∧ z.1 t = G.N.embedding j))
    (u v x : Fin k) : G.term C b z i j s t u v x = 0 := by
  rw [term,G.inserted_zero C z _ _ hst (by rwa [ab_index,ba_index])]
  simp

omit [NeZero r] in
theorem term_match (hη : 0 < G.N.η.p) (hs : s ∈ G.D) (ht : t ∈ G.Dᶜ)
    (hf : z.1 s = G.N.embedding i ∧ z.1 t = G.N.embedding j)
    (u v x : Fin k) :
    G.term C b z i j s t u v x =
      multiplier k G.N.η ^ 2 * G.output C b
        ((pair s t z.1 (inputPair b u v x) (outputPair b u v x),z.2),u,v) := by
  rw [term,G.inserted_match C z _ _ hη hs ht (by rw [ab_index]; exact hf.1)
    (by rw [ba_index]; exact hf.2),Matrix.smul_apply,smul_eq_mul,ab_replace,ba_replace,
    mul_left_comm]
  rfl

theorem opening_term (hη : 0 < G.N.η.p) (hs : s ∈ G.D) (ht : t ∈ G.Dᶜ) :
    Haar.factor (Fin k) (Fin r) * Haar.invSquare (dims k r) *
      (∑ u, ∑ v, ∑ x, G.term C b z i j s t u v x) =
    reinsert G.N.embedding (choices k) s t
      ((rate G.N.η:ℂ) • hole C b s t (G.output C b)) z i j := by
  have hst : s ≠ t := fun he => Finset.mem_compl.mp ht (he ▸ hs)
  rw [reinsert]
  by_cases hf : z.1 s = G.N.embedding i ∧ z.1 t = G.N.embedding j
  · rw [ite_eq_left hf,Pi.smul_apply,smul_eq_mul,hole_at C b hst]
    simp only [G.term_match C b z i j hη hs ht hf,← Finset.mul_sum,Fintype.card_fin]
    rw [← mul_assoc,activation_ratio G.N.η hη]
    ring
  rw [ite_eq_right hf]
  simp [G.term_zero C b z i j hst hf]

end Experiment
end QuantumSwitch.Accuracy.Lower.Rare
