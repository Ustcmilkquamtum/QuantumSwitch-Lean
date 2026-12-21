import Accuracy.Optimal.Precision.Channel
import Accuracy.Optimal.Ranges
import Accuracy.Lower.Frame.Measurement
import Paper.Exact.Dimension

/-!
# One padded comb for every metric, orientation and visible frame

The reduction starts from the original adaptive simulation guarantee.
No covariance or fixed order of the simulator's actual choices is used.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}

abbrev WireOut (k K : ℕ) := Bit × Port k K
abbrev Circuit (k K n : ℕ) :=
  Comb (Device k K) (Device k K).controlled (Device k K).controlled n

variable {d M N q n : ℕ} {ε : ℝ}

abbrev Trace (C : Circuit k K n) := (Fin n → Env k K) × C.env

def physical (C : Circuit k K n) (D : Fin n → Box k K) (e : Trace C) : CMatrix (WireOut k K) :=
  lines C D e.1 e.2

theorem physical_map (C : Circuit k K n) (D : Fin n → Box k K) :
    C.run (fun j => MatrixMap.ofKraus (D j)) = MatrixMap.ofKraus (physical C D) :=
  C.ofKraus_run D

def Simulates (C : Circuit k K n) (ε : ℝ) : Prop :=
  ∀ A B : Channel (Port k K) (Port k K), ∃ Φ : Channel (WireOut k K) (WireOut k K),
    Φ.map = C.run (fun j => (Comb.alternating A B j).map) ∧ CompleteBound Φ (qSwitch A B) ε

variable [NeZero k] [NeZero K]

theorem restrict (hk : 8*K^2*k ≤ d) {c : SwitchCircuit (.dim d) M N} (h : c.Simulates ε) :
    ∃ c' : SwitchCircuit (Device k K) M N, c'.Simulates ε := by
  have hc : Fintype.card (Port k K) ≤ Fintype.card (Fin d) := by
    rw [card_port, Fintype.card_fin]
    exact hk
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  exact ⟨_, Paper.Exact.restrictTarget_simulates (a := Device k K) (b := .dim d)
    (ReferenceIsometry.ofInjective e e.injective)
    (QIT.Classical.basisState (((0,0),0,0,0) : Port k K)) h⟩

theorem schedule (hk : 8*K^2*k ≤ d) (hq : M + N ≤ q)
    {c : SwitchCircuit (.dim d) M N} (h : c.Simulates ε) :
    ∃ C : Circuit k K (2*q), Simulates C ε := by
  obtain ⟨c',hc⟩ := restrict hk h
  obtain ⟨C,hC⟩ := c'.schedule (((0,0),0,0,0) : Port k K) hq
  exact ⟨C,fun A B => ⟨c'.output A B,(hC A B).symm,hc A B⟩⟩

def fills (G : Geometry k) (O : Angles k K) (F : Frames k K) (j : Fin n) : Box k K :=
  if j.val % 2 = 0 then boxA G O F else boxB F

theorem fills_iso (G : Geometry k) (O : Angles k K) (F : Frames k K) (j : Fin n) :
    innerStep (T := Device k K) (fills G O F j) (fills G O F j) = 1 := by
  unfold fills
  split
  · exact boxA_iso _ _ _
  · exact boxB_iso _

def source (C : Circuit k K n) (G : Geometry k) (O : Angles k K) (F : Frames k K) :=
  physical C (fills G O F)

theorem Simulates.apply {C : Circuit k K n} (h : Simulates C ε)
    (G : Geometry k) (O : Angles k K) (F : Frames k K) :
    ∃ Φ : Channel (WireOut k K) (WireOut k K),
      Φ.map = MatrixMap.ofKraus (source C G O F) ∧
      CompleteBound Φ (qSwitch (chanA G O F) (chanB F)) ε := by
  obtain ⟨Φ,hΦ,he⟩ := h (chanA G O F) (chanB F)
  refine ⟨Φ,?_,he⟩
  rw [hΦ,source,← physical_map]
  congr 1
  funext j
  simp only [Comb.alternating, fills]
  split <;> rfl

end QuantumSwitch.Accuracy.Optimal.Precision
