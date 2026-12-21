import Accuracy.Optimal.Shared.Signed.Symbol

/-! # A finite family of probes for the norm of a signed block -/

open Matrix QIT MeasureTheory
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Signed
open Lower Lower.Frame Moments Precision Gaussian

variable {k : ℕ} {s : Finset (Vec (Fin k))} (hs : TestNet s)
  {c d : Bit} {t : ℝ}

abbrev Index {k : ℕ} (s : Finset (Vec (Fin k))) := s × s

def axes (c : Bit) (i : Index s) : Axes k := Panel.axes hs c i.1 i.2

def witness (c d : Bit) (t : ℝ) (i : Index s) := probe (axes hs d i) d c t

def fee (c d : Bit) (t : ℝ) (x : Sample k) :=
  1 + ∑ i, Real.exp (tiltScore (witness hs c d t i) x)

theorem fee_ge (c d : Bit) (t : ℝ) (x : Sample k) : 1 ≤ fee hs c d t x :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

theorem fee_continuous (c d : Bit) (t : ℝ) : Continuous (fee hs c d t) := by
  unfold fee tiltScore collectiveK
  fun_prop

theorem score_le (c d : Bit) (t : ℝ) (x : Sample k) (i : Index s) :
    tiltScore (witness hs c d t i) x ≤ Real.log (fee hs c d t x) := by
  apply (Real.le_log_iff_exp_le (zero_lt_one.trans_le (fee_ge hs _ _ _ _))).mpr
  exact (Finset.single_le_sum (f:=fun j => Real.exp (tiltScore (witness hs c d t j) x))
    (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)

theorem norm_detect (h : c ≠ d) (ht : 0 < t) (x : Sample k) :
    ‖symbol c d x‖ ≤ (k:ℝ)⁻¹ * (4 * (Real.log (fee hs c d t x) / (2*t))) := by
  refine (symbol_le c d x).trans (mul_le_mul_of_nonneg_left
    (portion_cross hs _ d c (div_nonneg (Real.log_nonneg (fee_ge hs c d t x))
      (by positivity)) ?_) (by positivity))
  intro v hv w hw
  let i : Index s := (⟨v,hv⟩,⟨w,hw⟩)
  have he := score_le hs c d t x i
  rw [witness,probe_score,Axes.moment_inner] at he
  rw [le_div_iff₀ (by positivity),mul_comm]
  simpa only [axes,Panel.axes,ite_true,ite_eq_right h,i,WithLp.toLp_ofLp] using he

theorem index_size (h : s.card ≤ 9^(2*k)) : (Fintype.card (Index s):ℝ) ≤ Real.exp (36*k) := by
  have he : (s.card:ℝ) ≤ Real.exp (18*k) := by
    refine (show (s.card:ℝ) ≤ 9^(2*k) by exact_mod_cast h).trans
      ((pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 9] :
        9 ≤ Real.exp 9) _).trans_eq ?_)
    rw [← Real.exp_nat_mul]
    push_cast
    congr 1
    ring
  simp only [Index,Fintype.card_prod,Fintype.card_coe,Nat.cast_mul]
  refine (mul_le_mul he he (by positivity) (by positivity)).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

end QuantumSwitch.Accuracy.Optimal.Shared.Signed
