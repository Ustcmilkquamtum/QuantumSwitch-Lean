import Accuracy.Lower.Labels
import Accuracy.Lower.Dephase
import Accuracy.Lower.Mass
import Accuracy.Lower.Entry
import QuantumSwitch.QueryComplexity.Switch

/-!
# The mixed response of a physical simulator

This connects the measured coherence on two complex diameters to the
two ordered marks of one fixed Kraus expansion. In particular the
projection extracting the private amplitudes is exact.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower

open Matrix QIT Function QuantumSwitch.Circuit

variable {S : Type} [DecidableEq S] {Ω : Finset S} {M N : ℕ}

def line {X Y K : Type} (U : K → Matrix Y X ℂ) (x : X) (y : Y) : K → ℂ :=
  fun k => U k y x

def sample (c : Tree Qubit.controlled Qubit.controlled Ω) (F : S → LocalMap) : ℂ :=
  c.run F (Matrix.single (0,1) (0,0) 1) (0,1) (0,0)

theorem sample_linear (c : Tree Qubit.controlled Qubit.controlled Ω) (A : S → Bool) :
    Along (names A Ω) (sample c) := by
  intro i hi R x y t
  unfold sample
  rw [c.run_update_add_smul i (names_sub _ _ hi)]
  rfl

private theorem ground_double {i j : S} (h : i ≠ j) :
    (fun s => cross ((markAt (markAt (fun _ : S => plain) false i) false j) s) plain) =
      update (update (fun _ => dephase) i up) j up := by
  funext s
  by_cases hj : s = j
  · subst s; simp [markAt, Ne.symm h, up]
  · by_cases hi : s = i
    · subst s; simp [markAt, h, up]
    · simp [markAt, hi, hj, dephase]

namespace Plan
variable {c : Tree Qubit.controlled Qubit.controlled Ω}

def correlation (t : Plan c) (A : S → Bool) : ℂ :=
  overlap (line (t.base (fun _ => plain)) (0,0) (0,0))
    (line (t.twice A false (fun _ => plain)) (0,1) (0,1))

theorem pair_map (t : Plan c) (A : S → Bool) :
    cross (t.twice A false (fun _ => plain)) (t.base (fun _ => plain)) +
      cross (t.twice (other A) false (fun _ => plain)) (t.base (fun _ => plain)) =
      ∑ i ∈ names A Ω, ∑ j ∈ names (other A) Ω,
        c.run (update (update (fun _ => dephase) i up) j up) := by
  rw [← cross_add_left, twice_sum, cross_sum_left]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [once_sum, cross_sum_left]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h : i ≠ j := fun e => Finset.disjoint_left.mp (names_disjoint A Ω) hi (e.symm ▸ hj)
  rw [cross_base, ground_double h]

theorem pair_response (t : Plan c) (A : S → Bool) :
    marked (names A Ω) (marked (names (other A) Ω) (sample c) up) up (fun _ => dephase) =
      t.correlation A + t.correlation (other A) := by
  have h := congrArg (fun F : MatrixMap CT CT =>
    F (Matrix.single (0,1) (0,0) 1) (0,1) (0,0)) (t.pair_map A)
  simpa only [marked, sample, correlation, overlap, line, LinearMap.sum_apply,
    LinearMap.add_apply, Matrix.add_apply, Matrix.sum_apply, cross_single] using h.symm

end Plan

def isA : Slots M N → Bool := Sum.elim (fun _ => true) (fun _ => false)

theorem names_A :
    (names (isA : Slots M N → Bool) Finset.univ).card = M := by
  have he : names (isA : Slots M N → Bool) Finset.univ =
      Finset.univ.map (Embedding.inl : Fin M ↪ Slots M N) := by
    ext s
    cases s <;> simp [isA]
  rw [he, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem names_B :
    (names (other (isA : Slots M N → Bool)) Finset.univ).card = N := by
  have he : names (other (isA : Slots M N → Bool)) Finset.univ =
      Finset.univ.map (Embedding.inr : Fin N ↪ Slots M N) := by
    ext s
    cases s <;> simp [other, isA]
  rw [he, Finset.card_map, Finset.card_univ, Fintype.card_fin]

variable {c : SwitchCircuit Qubit M N} {ε : ℝ}

theorem simulated_entry (h : c.Simulates ε) (X Y : Channel Bit Bit) (i j u v : CT) :
    ‖(c.output X Y).map (Matrix.single i j 1) u v -
      (qSwitch X Y).map (Matrix.single i j 1) u v‖ ≤ 8 * ε := by
  have hh := complete_entry (h X Y) i j u v
  rw [show Fintype.card (Fin 2 × Qubit) = 4 by decide] at hh
  norm_num at hh
  linarith

theorem sample_response (h : c.Simulates ε) (a b : Bool) (t s : ℝ)
    (ht : |t| ≤ 1) (hs : |s| ≤ 1) :
    ‖sample c (perturb (names isA Finset.univ)
      (perturb (names (other isA) Finset.univ) (fun _ => dephase) (direction up down b) s)
        (direction up down a) t) -
      ((t : ℂ) * phase a) * ((s : ℂ) * phase b)‖ ≤ 8 * ε := by
  obtain ⟨X,hX⟩ := edge_physical a t ht
  obtain ⟨Y,hY⟩ := edge_physical b s hs
  have hb := simulated_entry h X Y (0,1) (0,0) (0,1) (0,0)
  rw [switch_edge hX hY] at hb
  have hf : perturb (names (isA : Slots M N → Bool) Finset.univ)
      (perturb (names (other isA) Finset.univ) (fun _ => dephase) (direction up down b) s)
        (direction up down a) t =
      fun s => (Sum.elim (fun _ => X) (fun _ => Y) s).map := by
    funext r
    cases r <;> simp [perturb, isA, other, hX, hY] <;> rfl
  rw [hf]
  exact hb

theorem Plan.mixed (t : Plan c) (h : c.Simulates ε) (hm : 0 < M) (hn : 0 < N) :
    ‖t.correlation isA + t.correlation (other isA) - 1‖ ≤
      (Real.exp 1 ^ 2 + 1) * N * ((Real.exp 1 ^ 2 + 1) * M * (8 * ε)) := by
  have he := mixed_response (sample_linear c isA) (sample_linear c (other isA))
    (names_disjoint _ _) (by rw [names_A]; exact hm) (by rw [names_B]; exact hn)
    (fun _ => dephase) up down (sample_response h)
  have eq := t.pair_response (other isA)
  rw [other_other] at eq
  simp only [eq, names_B, names_A] at he
  rw [add_comm]
  exact he

end QuantumSwitch.Accuracy.Lower
