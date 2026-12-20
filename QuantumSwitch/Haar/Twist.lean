import QuantumSwitch.Haar.Waves

/-! # Phasing arbitrary bihomogeneous inputs, including the zero polynomial -/

open Finset
open scoped ComplexConjugate Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Haar

variable {E K : Type} [Fintype K] [DecidableEq K] {n m : ℕ} {p : BiPoly E K}

open Classical in
def parts (n m : ℕ) (p : BiPoly E K) : Tone → BiPoly E K :=
  if h : BiHom n m p ∧ p ≠ 0 then (split_tones h.1).choose else fun _ => 0

theorem parts_mem (n m : ℕ) (p : BiPoly E K) (t : Tone) :
    parts n m p t ∈ component E K n m t := by
  rw [parts]
  split
  · rename_i h
    exact (split_tones h.1).choose_spec.1 _
  exact Submodule.zero_mem _

theorem parts_sum (hp : BiHom n m p) : ∑ t ∈ tones n m, parts n m p t = p := by
  by_cases he : p = 0
  · simp [he,parts]
  simp only [parts,dite_eq_left (And.intro hp he)]
  exact (split_tones hp).choose_spec.2

def twist (n m : ℕ) (p : BiPoly E K) (z w : ℂ) : BiPoly E K :=
  ∑ t ∈ tones n m, phase z w t • parts n m p t

@[simp] theorem twist_zero (n m : ℕ) (z w : ℂ) :
    twist n m (0 : BiPoly E K) z w = 0 := by simp [twist,parts]

theorem twist_one (hp : BiHom n m p) : twist n m p 1 1 = p := by
  simpa [twist,phase] using parts_sum hp

variable [Fintype E] [DecidableEq E] {L : Type} [Fintype L] [DecidableEq L] [Nonempty L]

theorem norm_twist (M N : Model E K L) (hp : BiHom n m p)
    {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ‖embedL L (M.two N (twist n m p z w))‖ = ‖embedL L (M.two N p)‖ := by
  have h := norm_components M N (tones n m) (fun i _ => parts_mem n m p i)
    (phase z w) (fun i _ => phase_norm hz hw i)
  rw [parts_sum hp] at h
  exact h

variable [Nonempty E] {N M : ℕ} {q : BiPoly E K}

theorem wave_pair (ι : K ↪ E) (x y : E × K) (hn : n ≤ N) (hm : m ≤ M)
    (hp : BiHom n m p) (hq : Lowered n m q) :
    Wave (Fintype.card E) N M
      (fun z w => bip (ev ι (twist (n-1) (m-1) q z w))
        (bra ι x y (twist n m p z w))) (bip (ev ι q) (diff ι x y p)) := by
  by_cases he : n = 0 ∨ m = 0
  · rw [hq.2 he]
    simpa [bip] using Wave.zero (Fintype.card E) N M
  cases n with
  | zero => exact (he (.inl rfl)).elim
  | succ n =>
    cases m with
    | zero => exact (he (.inr rfl)).elim
    | succ m =>
      have ha (b c : Tone) :
          Wave (Fintype.card E) N M
            (fun z w => bip (ev ι (phase z w b • parts n m q b))
              (bra ι x y (phase z w c • parts (n+1) (m+1) p c)))
            (bip (ev ι (parts n m q b)) (diff ι x y (parts (n+1) (m+1) p c))) := by
        simp only [map_smul,bip_smul_left]
        simp only [bip_smul]
        rw [bip_diff ι x y (parts_mem n m q b) (parts_mem (n+1) (m+1) p c)]
        apply Wave.atom
        intro h
        exact bip_bra_band ι x y (parts_mem n m q b) (parts_mem (n+1) (m+1) p c)
          (fun he => h (mem_bandBox.mpr ⟨he.1.trans (by omega),he.2.trans (by omega)⟩))
      have hu := Wave.sum (tones n m) _ _ (fun b _ =>
        Wave.sum (tones (n+1) (m+1)) _ _ (fun c _ => ha b c))
      have ht : BiHom n m q := hq.1
      conv => arg 5; rw [← parts_sum ht,← parts_sum hp]
      simp only [twist,Nat.add_sub_cancel,map_sum,bip_sum_left]
      simp only [bip_sum]
      exact hu

end QuantumSwitch.Haar
