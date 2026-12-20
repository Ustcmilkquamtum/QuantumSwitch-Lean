import QuantumSwitch.QueryComplexity.Stored
import QuantumSwitch.Stinespring.Port.Upper

/-! # Accuracy note §2, upper bounds with the integer port budget -/

open QIT Real
noncomputable section
namespace QuantumSwitch.Accuracy.Upper

variable {T : Register} [Nonempty T] {ε : ℝ}

def budget (d : ℕ) (ε : ℝ) : ℕ := d * (d+1) / 2 * ⌈π / √ε⌉₊ + 1

theorem dilation (hd : 2 ≤ Fintype.card T) (hε : 0 < ε) :
    ∃ q, DilationFeasible T (T.tensor T) (canonical T) ε q ∧
      q ≤ budget (Fintype.card T) ε := by
  obtain ⟨m,R₀,H,U,V,read,hm,he⟩ := Port.d_program hd hε
  refine ⟨m+1,?_,Nat.succ_le_succ hm⟩
  exact DilationCircuit.of_live (T := T) (E := T.tensor T) (H := H) (R₀ := R₀)
    (q := m+1) (canonical T) U V read he

theorem one (hd : 2 ≤ Fintype.card T) (hε : 0 < ε) :
    ∃ q, OneFeasible T ε q ∧ q ≤ budget (Fintype.card T) ε := by
  obtain ⟨m,R₀,H,U,V,read,hm,he⟩ := Port.q_program hd hε
  refine ⟨m+1,?_,Nat.succ_le_succ hm⟩
  exact Stored.of_program (T := T) (H := H) (R₀ := R₀) (q := m) U V read he

/-- Equations labelled `dupper` and `oneupper`. The call to B is charged in Qone. -/
theorem port_bound (hd : 2 ≤ Fintype.card T) (hε : 0 < ε) :
    D T ε ≤ (budget (Fintype.card T) ε : ℕ∞) ∧
      Qone T ε ≤ (budget (Fintype.card T) ε : ℕ∞) :=
  ⟨minimumCost_le_iff.mpr (dilation hd hε),minimumCost_le_iff.mpr (one hd hε)⟩

theorem budget_bound {d : ℕ} (hd : 2 ≤ d) (hε : 0 < ε) (he : ε ≤ 1) :
    (budget d ε : ℝ) ≤ (π + 2) * (d : ℝ)^2 / √ε := by
  have hs : 0 < √ε := sqrt_pos.mpr hε
  have hs' : √ε ≤ 1 := by simpa using sqrt_le_sqrt he
  have ht : d * (d+1) / 2 ≤ d^2 := by
    have := Nat.mul_le_mul_left d (show d+1 ≤ d*2 by omega)
    rw [← Nat.mul_assoc,← pow_two] at this
    omega
  have hd' : 2 ≤ (d : ℝ) := by exact_mod_cast hd
  have hc := Nat.ceil_lt_add_one (by positivity : 0 ≤ π / √ε)
  have hc' : (⌈π / √ε⌉₊ : ℝ) * √ε ≤ π + 1 := by
    have h := mul_le_mul_of_nonneg_right hc.le hs.le
    rw [add_mul,div_mul_cancel₀ _ hs.ne',one_mul] at h
    linarith
  have hh := mul_le_mul (show ((d * (d+1) / 2 : ℕ) : ℝ) ≤ (d : ℝ)^2 by exact_mod_cast ht)
    hc' (by positivity) (by positivity)
  rw [le_div_iff₀ hs, budget,Nat.cast_add,Nat.cast_one,Nat.cast_mul,add_mul,mul_assoc]
  nlinarith only [hh,hs',hd']

/-- The upper half of A.S2.2, uniform in both variables. -/
theorem uniform (hd : 2 ≤ Fintype.card T) (hε : 0 < ε) (he : ε ≤ 1/4) :
    (∃ q, OneFeasible T ε q ∧ (q : ℝ) ≤ (π+2) * (Fintype.card T : ℝ)^2 / √ε) ∧
    ∃ q, DilationFeasible T (T.tensor T) (canonical T) ε q ∧
      (q : ℝ) ≤ (π+2) * (Fintype.card T : ℝ)^2 / √ε := by
  have hu := budget_bound hd hε (by linarith)
  obtain ⟨q,hq,hq'⟩ := one hd hε
  obtain ⟨r,hr,hr'⟩ := dilation hd hε
  exact ⟨⟨q,hq,(Nat.cast_le.mpr hq').trans hu⟩,r,hr,(Nat.cast_le.mpr hr').trans hu⟩

end QuantumSwitch.Accuracy.Upper
