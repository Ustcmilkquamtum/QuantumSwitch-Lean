import Paper.Exact.TwoSlot
import Paper.Exact.Mixture

/-!
# The one-use obstruction (Theorem S2.4)

The positive SWITCH term is incompatible with the causal tests. A finite
sum of two-slot processes is covered, so the selected-pair identity can
also be used without dividing by the number of pairs.
-/

noncomputable section
namespace QuantumSwitch.Paper.Exact

open QIT QuantumSwitch.Circuit
open scoped Matrix

variable {S J : Type} [DecidableEq S] [Fintype J]

/-- Allow the residual coefficients to depend arbitrarily on the
unitary inputs. This includes every identity-diluted SWITCH. -/
def HasSwitchTerm (M : Q → Q → ProcessMap) (w : ℂ) : Prop :=
  ∀ U V : Q, Uᴴ * U = 1 → Vᴴ * V = 1 → ∃ a b d : ℂ,
    M U V = w • ad (switched U V) + a • ad (common U) +
      b • ad (common V) + d • ad (common 1)

theorem no_switch_term {K : Type} [Fintype K] (G : K → Form P)
    (A : K → Bool) (hA : ∑ k, (if A k then testA (G k) else testB (G k)) = 0)
    {w : ℂ} (hw : w ≠ 0)
    (hterm : HasSwitchTerm (fun U V => ∑ k, ad (G k U V)) w) : False := by
  refine no_causal_target hw ?_ A hA
  intro U V hU hV
  obtain ⟨a, b, d, hM⟩ := hterm U V hU hV
  refine ⟨a, b, d, ?_⟩
  intro F H
  have h := congrArg (atChoi F H) hM
  simpa only [map_sum, atChoi_ad, map_add, map_smul, smul_eq_mul] using h

/-- A raw sum over any finite list of two-slot physical processes. -/
theorem no_collection (i j : J → S) (h : ∀ r, i r ≠ j r)
    (c : ∀ r, QubitCircuit {i r, j r}) {w : ℂ} (hw : w ≠ 0)
    (hs : HasSwitchTerm
      (fun U V => ∑ r, (c r).run (fun s => ad (putPair (i r) (j r) U V s))) w) :
    False := by
  choose K G A hm ht using fun r => two_slot (c r) (h r)
  let L := Σ r, (K r).basis
  let F : L → Form P := fun k => G k.1 k.2
  let B : L → Bool := fun k => A k.1 k.2
  apply no_switch_term F B _ hw
  · show HasSwitchTerm (fun U V => ∑ k : Σ r, (K r).basis, ad (G k.1 k.2 U V)) w
    simp only [Fintype.sum_sigma, hm]
    exact hs
  · change (∑ k : Σ r, (K r).basis,
        (if A k.1 k.2 then testA (G k.1 k.2) else testB (G k.1 k.2))) = 0
    simp only [Fintype.sum_sigma, ht, Finset.sum_const_zero]

theorem diluted_unitary {a b : ℝ} (ha : a ∈ Set.Ioc 0 1) (hb : b ∈ Set.Ioc 0 1)
    (U V : Q) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    (diluted ha hb (unitaryChannel U hU) (unitaryChannel V hV)).map =
      ((a : ℂ) * b) • ad (switched U V) + ((a : ℂ) * (1 - b)) • ad (common U) +
      ((1 - (a : ℂ)) * b) • ad (common V) +
      ((1 - (a : ℂ)) * (1 - b)) • ad (common 1) := by
  have hX : (unitaryChannel U hU).map = ad U := rfl
  have hY : (unitaryChannel V hV).map = ad V := rfl
  have hI : (Channel.idChannel Bit).map = ad 1 := ad_one_map.symm
  rw [diluted_map, unitary_switch hX hY, unitary_switch hX hI, unitary_switch hI hY,
    unitary_switch hI hI, switched_id_left, switched_id_left, switched_id_right]

/-- Theorem S2.4, including both endpoints at full strength.
The premise quantifies only over pairs of genuine unitary operators. -/
theorem no_one_use_unitary {i j : S} (h : i ≠ j) (c : QubitCircuit {i,j})
    {a b : ℝ} (ha : a ∈ Set.Ioc 0 1) (hb : b ∈ Set.Ioc 0 1) :
    ¬ ∀ U V : Q, ∀ (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1),
      c.run (fun s => ad (putPair i j U V s)) =
        (diluted ha hb (unitaryChannel U hU) (unitaryChannel V hV)).map := by
  intro he
  obtain ⟨K, G, A, hm, ht⟩ := two_slot c h
  have hw : (a : ℂ) * b ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ha.1.ne')
    (Complex.ofReal_ne_zero.mpr hb.1.ne')
  apply no_switch_term G A ht hw
  intro U V hU hV
  refine ⟨(a : ℂ) * (1 - b), (1 - (a : ℂ)) * b, (1 - (a : ℂ)) * (1 - b), ?_⟩
  exact (hm U V).trans ((he U V hU hV).trans (diluted_unitary ha hb U V hU hV))

end QuantumSwitch.Paper.Exact
