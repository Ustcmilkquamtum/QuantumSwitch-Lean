import Accuracy.Lower.Encoded.Program.Purification

/-!
# Summing the residual Kraus labels at one selected port
-/

namespace QuantumSwitch.Accuracy.Lower.Rare.Encoded

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open scoped ComplexConjugate Kronecker Matrix.Norms.L2Operator

noncomputable section

namespace Ports

open QuantumSwitch.Young.Bell
variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T] {m : ℕ}
  {X : Type}

theorem gain_one (A : Channel T T) (s : Fin m) (F : T × T → CMatrix X) :
    ∑ u : Rest (T × T) s, ∑ h : ListReg T m,
      (gain A ⟨s,u⟩ h * conj (gain A ⟨s,u⟩ h)) • F (h s) =
        (Fintype.card T : ℂ)⁻¹ • ∑ i, F i := by
  have he (u : Rest (T × T) s) :
      ∑ h : ListReg T m, (gain A ⟨s,u⟩ h * conj (gain A ⟨s,u⟩ h)) • F (h s) =
        ∑ i, ∑ v : Rest (T × T) s,
          ((Fintype.card T : ℂ)⁻¹ * (restScalar A s u v * conj (restScalar A s u v))) • F i := by
    rw [← (Port.pick (T × T) s).symm.sum_comp,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun v _ => ?_
    change (gain A ⟨s,u⟩ (Port.fill s i v) * conj (gain A ⟨s,u⟩ (Port.fill s i v))) •
      F (Port.fill s i v s) = _
    rw [gain,Port.restrict_fill,Port.fill_self,map_mul,mul_mul_mul_comm,amplitude_sq]
  simp_rw [he]
  rw [Finset.sum_comm,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [← Finset.sum_smul,← Finset.mul_sum,rest_sum,mul_one]

theorem gain_sum (A : Channel T T) (m : ℕ) (F : T × T → CMatrix X) :
    ∑ i : Tag T m, ∑ h : ListReg T m,
      (gain A i h * conj (gain A i h)) • F (h i.1) =
        ((m : ℂ) / Fintype.card T) • ∑ j, F j := by
  rw [Fintype.sum_sigma]
  simp only [gain_one,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ,smul_smul,div_eq_mul_inv]

theorem gain_pair (A B : Channel T T) (m : ℕ) (F : (T × T) × T × T → CMatrix X) :
    ∑ p : Tag T m × Tag T m, ∑ h : ListReg T m × ListReg T m,
      (gain A p.1 h.1 * conj (gain A p.1 h.1)) •
      (gain B p.2 h.2 * conj (gain B p.2 h.2)) • F (h.1 p.1.1,h.2 p.2.1) =
        (((m : ℂ) / Fintype.card T)^2) • ∑ j, F j := by
  conv_lhs =>
    rw [Fintype.sum_prod_type]
    enter [2,i,2,j]
    rw [Fintype.sum_prod_type]
  conv_rhs =>
    arg 2
    rw [Fintype.sum_prod_type]
  have he (i : Tag T m) (u : ListReg T m) :
      ∑ j : Tag T m, ∑ v : ListReg T m,
        (gain B j v * conj (gain B j v)) • F (u i.1,v j.1) =
      ((m : ℂ) / Fintype.card T) • ∑ t, F (u i.1,t) :=
    gain_sum B m (fun t => F (u i.1,t))
  rw [sq,mul_smul,← gain_sum A m (fun s => ∑ t, F (s,t))]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [smul_comm ((m : ℂ) / Fintype.card T),← he]
  simp only [Finset.smul_sum]

end Ports

end

end QuantumSwitch.Accuracy.Lower.Rare.Encoded
