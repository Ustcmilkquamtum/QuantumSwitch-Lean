import Accuracy.Lower.Rare.Ideal

/-!
# Bell probes and visible readout

The two data coordinates in each output amplitude are ordered with
the reference first. The discarded registers retain the same indexing
for all controls and all four input sectors.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare

open Matrix QIT
open QuantumSwitch.Accuracy.Lower.Frame (bell bell_norm_sq Pair Bound weight_prod weight_scale runVec)
open scoped ComplexConjugate Kronecker

variable {k : ℕ} {E : Type}

def display (d : Address) (i : Fin k) : View k := (d.1,d.2,i)

def regroup (k : ℕ) : Address × Pair k ≃ View k × Fin k where
  toFun z := (display z.1 z.2.2,z.2.1)
  invFun z := ((z.1.1,z.1.2.1),z.2,z.1.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def probe (b : Bit) (S : Mask) (z : View k × Fin k) : ℂ :=
  if z.1 = display (b,S,neither) z.2 then bell k else 0

theorem probe_weight [NeZero k] (b : Bit) (S : Mask) :
    weight (probe (k := k) b S) = 1 := by
  rw [Frame.weight_prod_right]
  have he (i : Fin k) : weight (fun y : View k => probe b S (y,i)) = (k : ℝ)⁻¹ := by
    rw [weight,Finset.sum_eq_single (display (b,S,neither) i)]
    · simp [probe,bell_norm_sq]
    · intro y _ hy
      simp [probe,hy]
    · simp
  simp [he,NeZero.ne k]

theorem probe_orthogonal {b d : Bit} (h : b ≠ d) (S T : Mask) :
    overlap (probe (k := k) b S) (probe d T) = 0 := by
  apply Finset.sum_eq_zero
  intro z _
  by_cases hz : z.1 = display (b,S,neither) z.2
  · have hn : z.1 ≠ display (d,T,neither) z.2 := by simp [hz,display,h]
    simp [probe,hn]
  · simp [probe,hz]

def readout (d : Address) : Matrix (Pair k) (View k × Fin k) ℂ :=
  Matrix.of fun i z => if (regroup k) (d,i) = z then 1 else 0

theorem readout_apply (d : Address) (v : View k × Fin k → ℂ) (u t : Fin k) :
    (readout d *ᵥ v) (u,t) = v (display d t,u) := by
  rw [Matrix.mulVec,dotProduct,Finset.sum_eq_single (regroup k (d,u,t))]
  · rw [readout,Matrix.of_apply,ite_eq_left rfl,one_mul]
    rfl
  · intro z _ hz
    rw [readout,Matrix.of_apply,ite_eq_right (Ne.symm hz),zero_mul]
  · simp

theorem readout_sum (v : View k × Fin k → ℂ) :
    ∑ d : Address, weight (readout d *ᵥ v) = weight v := by
  rw [← Frame.weight_reindex (regroup k) v,weight_prod]
  refine Finset.sum_congr rfl fun d _ => congrArg weight ?_
  funext ⟨u,t⟩
  exact readout_apply d v u t

theorem readout_bound (d : Address) : Bound 1 (readout (k := k) d) := by
  intro v
  rw [one_mul,← readout_sum]
  exact Finset.single_le_sum (f := fun d => weight (readout d *ᵥ v))
    (fun _ _ => weight_nonneg _) (Finset.mem_univ d)

def piece (K : E → CMatrix (View k)) (b : Bit) (S : Mask) (d : Address)
    (p : E × Pair k) : ℂ :=
  bell k * K p.1 (display d p.2.2) (display (b,S,neither) p.2.1)

def sectorVec (K : E → CMatrix (View k)) (b : Bit) (S J : Mask) :=
  piece K b S (b,S,J)

def selected (K : E → CMatrix (View k)) (b : Bit) := sectorVec K b both both

theorem run_probe (K : E → CMatrix (View k)) (b : Bit) (S : Mask) (e : E)
    (y : View k) (u : Fin k) :
    runVec K (probe b S) e (y,u) = bell k * K e y (display (b,S,neither) u) := by
  rw [runVec,Matrix.mulVec,dotProduct]
  rw [Fintype.sum_prod_type_right]
  simp only [Matrix.kroneckerMap_apply,Matrix.one_apply,probe]
  rw [Finset.sum_eq_single u]
  · simp [mul_ite,mul_comm]
  · intro t _ ht
    simp [Ne.symm ht]
  · simp

theorem readout_piece (K : E → CMatrix (View k)) (b : Bit) (S : Mask) (d : Address)
    (e : E) :
    readout d *ᵥ runVec K (probe b S) e = fun t => piece K b S d (e,t) := by
  funext ⟨u,t⟩
  rw [readout_apply,run_probe]
  rfl

variable [Fintype E]

theorem piece_test (K : E → CMatrix (View k)) (b : Bit) (S : Mask) (d : Address) :
    (Frame.test K (probe b S) (probe b S) ((readout d)ᴴ * readout d)).re =
      weight (piece K b S d) := by
  rw [Frame.test_weight,Complex.ofReal_re,weight_prod]
  simp only [readout_piece]

theorem piece_sum [NeZero k] {K : E → CMatrix (View k)} {Φ : Channel (View k) (View k)}
    (hK : Φ.map = MatrixMap.ofKraus K) (b : Bit) (S : Mask) :
    ∑ d : Address, weight (piece K b S d) = 1 := by
  have ht : (Φ.prod (Channel.idChannel (Fin k))).map =
      MatrixMap.ofKraus (fun e => K e ⊗ₖ (1 : CMatrix (Fin k))) := by
    change MatrixMap.kron Φ.map (Channel.idChannel (Fin k)).map = _
    rw [hK,Comb.kraus_memory (T := .of (View k)) (.dim k)]
  simp_rw [weight_prod (piece K b S _)]
  rw [Finset.sum_comm]
  simp_rw [← readout_piece, readout_sum]
  exact (weight_channel _ ht (probe b S)).trans (probe_weight b S)

end QuantumSwitch.Accuracy.Lower.Rare
