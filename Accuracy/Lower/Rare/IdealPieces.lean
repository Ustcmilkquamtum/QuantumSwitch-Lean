import Accuracy.Lower.Rare.Probe

/-!
# Ideal visible amplitudes and their weights

At unit activation probability and with both labels enabled, every
nonzero component of the ideal output is in the two-flip sector.
Normalization then gives its weight for every activation probability.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare

open Matrix QIT
open QuantumSwitch.Accuracy.Lower.Frame (bell Pair weight_scale)

variable {k : ℕ} {E F : Type} [Fintype E] [Fintype F]
  (A : Branches k E) (B : Branches k F) (P : Probability)

def valid (b : Bit) (S : Mask) : Finset Address :=
  Finset.univ.filter fun d => d.1 = b ∧ d.2.1 = S ∧ allows S d.2.2

@[simp] theorem valid_iff (b : Bit) (S : Mask) (d : Address) :
    d ∈ valid b S ↔ d.1 = b ∧ d.2.1 = S ∧ allows S d.2.2 := by
  simp only [valid,Finset.mem_filter, Finset.mem_univ,true_and]

theorem ideal_piece (b : Bit) (S : Mask) (d : Address) (z : E × F) (u v : Fin k) :
    piece (ideal A B P) b S d (z,u,v) =
      bell k * if d.1 = b ∧ (S,triggered A B z) = d.2 then
        (P.coefficient S (triggered A B z) : ℂ) * logical b (A.op z.1) (B.op z.2) v u
      else 0 := by
  exact congrArg (bell k * ·) (ideal_entry A B P z b d.1 S d.2 v u)

theorem ideal_invalid (b : Bit) (S : Mask) {d : Address} (h : d ∉ valid b S) :
    piece (ideal A B P) b S d = 0 := by
  funext ⟨z,u,v⟩
  rw [ideal_piece]
  split
  · rename_i ht
    have hn : ¬allows S (triggered A B z) := by
      intro hs
      apply h
      rw [valid_iff,← ht.2]
      exact ⟨ht.1,rfl,hs⟩
    simp [P.coefficient_forbidden hn]
  · simp

theorem ideal_sector (b : Bit) (S J : Mask) (z : E × F) (u v : Fin k) :
    sectorVec (ideal A B P) b S J (z,u,v) =
      if triggered A B z = J then
        (P.coefficient S J : ℂ) * (bell k * logical b (A.op z.1) (B.op z.2) v u)
      else 0 := by
  rw [sectorVec,ideal_piece]
  by_cases ht : triggered A B z = J <;> simp [ht,mul_left_comm]

theorem ideal_attenuated (b : Bit) {S J : Mask} (h : allows S J) :
    sectorVec (ideal A B P) b S J =
      (P.attenuation S J : ℂ) • sectorVec (ideal A B P) b J J := by
  funext ⟨z,u,v⟩
  rw [Pi.smul_apply,smul_eq_mul,ideal_sector,ideal_sector,P.coefficient_allowed h,
    Complex.ofReal_mul]
  split <;> simp [mul_assoc]

def certain : Probability := ⟨1,zero_le_one,le_rfl⟩

theorem certain_both (J : Mask) :
    certain.coefficient both J = if J = both then 1 else 0 := by
  rcases J with ⟨a,b⟩
  cases a <;> cases b <;>
    simp [Probability.coefficient,Probability.amplitude,both,Probability.a,
      Probability.root,certain]

theorem ideal_certain_out (b : Bit) {d : Address} (h : d ≠ (b,both,both)) :
    piece (ideal A B certain) b both d = 0 := by
  funext ⟨z,u,v⟩
  rw [ideal_piece,certain_both]
  have hn : (d.1 = b ∧ (both,triggered A B z) = d.2) → triggered A B z ≠ both :=
    fun h₁ h₂ => h (Prod.ext h₁.1 (h₂ ▸ h₁.2.symm))
  split
  · rename_i h₁
    rw [ite_eq_right (hn h₁)]
    simp
  · simp

theorem ideal_certain_weight [NeZero k] (b : Bit) :
    weight (selected (ideal A B certain) b) = 1 := by
  have ht := piece_sum (ideal_map A B certain) b both
  rw [Finset.sum_eq_single (b,both,both)] at ht
  · exact ht
  · intro d _ hd
    rw [ideal_certain_out A B b hd,weight_zero]
  · simp

theorem selected_ideal (b : Bit) :
    selected (ideal A B P) b = (P.p : ℂ) • selected (ideal A B certain) b := by
  funext ⟨z,u,v⟩
  rw [selected,Pi.smul_apply,smul_eq_mul,selected,ideal_sector,ideal_sector,
    P.coefficient_both,certain.coefficient_both]
  split <;> simp [certain]

theorem selected_weight [NeZero k] (b : Bit) : weight (selected (ideal A B P) b) = P.p ^ 2 := by
  rw [selected_ideal,weight_scale,ideal_certain_weight,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg P.nonneg,mul_one]

end QuantumSwitch.Accuracy.Lower.Rare
