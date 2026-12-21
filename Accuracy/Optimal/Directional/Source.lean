import Accuracy.Optimal.Directional.WordShadow
import Accuracy.Optimal.Precision.Signed.Induct

/-! # Keep the source group and put the target group in a fresh spectator -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Directional

open QIT Matrix Lower Lower.Frame Moments Shared Precision
open scoped ComplexConjugate Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K n q : ℕ}

def source (d : Bit) : Release k → Release k
  | none => none
  | some (g,p) => if g = d then some (g,p) else none

def hidden (d : Bit) : Release k → Release k
  | none => none
  | some (g,p) => if g = d then none else some (g,p)

def sieve (k : ℕ) (d : Bit) : Shadow (Release k) (Release k) (Release k) where
  keep := source d
  other := hidden d
  unique := by
    rintro (_|⟨c,p⟩) (_|⟨e,q⟩) <;> simp [source,hidden]
    all_goals split_ifs <;> simp_all

theorem Shadow.pull_real {X Y Z : Type} [DecidableEq Z] (s : Shadow X Y Z)
    (r : ℝ) (A : CMatrix Y) : s.pull (r • A) = r • s.pull A := by
  ext i j
  by_cases h : s.other i = s.other j <;> simp [h]

theorem sieve_unit (u : Axes k) (d : Bit) (i j : Data k) :
    (sieve k d).pull (u.unitOp i j) =
      if i.1 = d ∧ j.1 = d then u.unitOp i j else 0 := by
  rcases i with ⟨a,i⟩
  rcases j with ⟨b,j⟩
  by_cases h : a = d ∧ b = d
  · rw [ite_eq_left h]
    obtain ⟨ha,hb⟩ := h
    subst a b
    ext r s
    rcases r with _|⟨x,y,z⟩
    · simp [sieve,source,Axes.unitOp_entry]
    rcases s with _|⟨x',y',z'⟩
    · simp [sieve,source,Axes.unitOp_entry]
    by_cases hx : x = d <;> by_cases hx' : x' = d <;>
      simp [sieve,source,hidden,hx,hx',Axes.unitOp_entry]
  rw [ite_eq_right h]
  ext r s
  rcases r with _|⟨x,y,z⟩
  · simp [sieve,source,Axes.unitOp_entry]
  rcases s with _|⟨x',y',z'⟩
  · simp [sieve,source,Axes.unitOp_entry]
  by_cases hx : x = d <;> by_cases hx' : x' = d
  · by_cases ha : d = a
    · have hb : d ≠ b := fun he => h ⟨ha.symm,he.symm⟩
      simp [sieve,source,hx,hx',Axes.unitOp_entry,hb]
    · simp [sieve,source,hx,hx',Axes.unitOp_entry,ha]
  all_goals simp [sieve,source,hidden,hx,hx',Axes.unitOp_entry]

theorem sieve_line (u v : Axes k) (d c e : Bit) :
    (sieve k d).pull (u.place (v.line c e)) =
      if c = d ∧ e = d then u.place (v.line c e) else 0 := by
  rw [u.place_units]
  simp only [Shadow.pull_sum,Shadow.pull_smul,sieve_unit]
  by_cases h : c = d ∧ e = d
  · rw [ite_eq_left h]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases he : i.1 = d ∧ j.1 = d
    · rw [ite_eq_left he]
    · simp [Axes.line_entry,h.1,h.2,he]
  rw [ite_eq_right h]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  by_cases he : i.1 = d ∧ j.1 = d
  · have hne : ¬ (i.1 = c ∧ j.1 = e) := by grind
    simp [Axes.line_entry,hne]
  · rw [ite_eq_right he,smul_zero]

theorem line_positive (u v : Axes k) (c : Bit) :
    0 ≤ u.place (v.line c c) := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (u.place (v.line c c))
  rw [Axes.place_adjoint,Axes.line_adj,u.place_mul,v.line_mul,ite_eq_left rfl] at h
  exact h.nonneg

open Double

theorem test_pair (u v : Axes k) {c d : Bit} (hne : c ≠ d) (γ : ℝ) :
    test u v γ = 1 + γ • (u.place (v.line c c) + u.place (v.line d d)) := by
  rw [Double.test,← joint u v hne,Axes.place_add]

theorem sieve_probe (u v : Axes k) (b : Bit) {c d : Bit} {t : ℝ}
    (hne : c ≠ d) (ht : t^2 < 1) :
    (sieve k b).pull (u.represent (Signed.probe v c d t)⁻¹) ≤ test u v (gain t) := by
  have hg : 0 ≤ gain t := div_nonneg (sq_nonneg _) (sub_nonneg.mpr ht.le)
  rw [probe_inv u v hne ht, test_pair u v hne,Double.cross,u.place_smul,u.place_add]
  simp only [Shadow.pull_add,Shadow.pull_real,Shadow.pull_one,sieve_line]
  have hb : b = c ∨ b = d := by fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all
  rcases hb with rfl|rfl
  · simp only [hne.symm,and_self,ite_false,ite_true,
      and_false,and_true,add_zero,smul_zero]
    exact add_le_add le_rfl (smul_le_smul_of_nonneg_left
      (le_add_of_nonneg_right (line_positive u v d)) hg)
  · simp only [hne,and_self,ite_false,ite_true,
      and_false,and_true,zero_add,add_zero,smul_zero]
    exact add_le_add le_rfl (smul_le_smul_of_nonneg_left
      (le_add_of_nonneg_left (line_positive u v c)) hg)

end QuantumSwitch.Accuracy.Optimal.Directional
