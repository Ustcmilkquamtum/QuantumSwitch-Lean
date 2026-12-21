import Accuracy.Optimal.Shared.MaskAction

/-!
# Normalization of all retiring outcomes

On the row cutoff all R-site contractions vanish. On its complement
their total effect dominates identity. Adding the cutoff gives a positive
definite normalizer that preserves all earlier subset symmetries.
-/

open Equiv Matrix QIT
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Young

variable {T : Type} [Fintype T] [DecidableEq T] {n R : ℕ}

theorem subsetSym_cut_zero (s : Finset (Fin n)) (hs : s.card = R)
    (hr : 0 < R) :
    subsetSym (wires T n) s * rowCut T n (R-1) = 0 := by
  apply mulVec_injective
  funext v
  rw [← mulVec_mulVec,zero_mulVec]
  exact rowCut_fixed_iff_sym_zero.mp
    (show rowCut T n (R-1) *ᵥ (rowCut T n (R-1) *ᵥ v) = _ by
      rw [mulVec_mulVec,rowCut_square]) s (by omega)

theorem symTotal_cut_zero (T : Type) [Fintype T] [DecidableEq T] (n : ℕ) (hr : 0 < R) :
    symTotal (wires T n) R * rowCut T n (R-1) = 0 := by
  rw [symTotal,Matrix.sum_mul]
  exact Finset.sum_eq_zero fun s hs => subsetSym_cut_zero s (Finset.mem_powersetCard.mp hs).2 hr

def retireGram (T : Type) [Fintype T] [DecidableEq T] (n R : ℕ) : CMatrix (Words n T) :=
  symTotal (wires T n) R + rowCut T n (R-1)

theorem retireGram_pos (T : Type) [Fintype T] [DecidableEq T] (n : ℕ) (hr : 0 < R) :
    (retireGram T n R).PosDef := by
  have h := symTotal_lower T n (R-1) R
  rw [Nat.sub_add_cancel hr,Nat.choose_self,Nat.cast_one,one_smul] at h
  have hh : 1 ≤ retireGram T n R := sub_le_iff_le_add.mp h
  have hp := (Matrix.PosDef.one (n := Words n T) (R := ℂ)).add_posSemidef
    (Matrix.le_iff.mp hh)
  rwa [add_sub_cancel] at hp

theorem retireGram_wires (R : ℕ) (g : Perm (Fin n)) :
    Commute (retireGram T n R) (wires T n g) :=
  (symTotal_commute (wires_unitary T n) R g).add_left (rowCut_perm T n _ g)

theorem retireGram_tensor (R n : ℕ) (A : CMatrix T) :
    Commute (retireGram T n R) (wordPower n A) :=
  (symTotal_tensor R _ (fun g => (show Commute (wires T n g) (wordPower n A)
    from Yoshida.perm_tensor_commute g A).symm)).symm.add_left (rowCut_tensor n _ _)

def retireRoot (T : Type) [Fintype T] [DecidableEq T] (n R : ℕ) : CMatrix (Words n T) :=
  invRoot (retireGram T n R)

theorem retireRoot_adjoint (T : Type) [Fintype T] [DecidableEq T] (n R : ℕ) :
    (retireRoot T n R)ᴴ = retireRoot T n R := invRoot_adjoint _

theorem retireRoot_wires (hr : 0 < R) (g : Perm (Fin n)) :
    Commute (retireRoot T n R) (wires T n g) :=
  invRoot_commute (retireGram_pos T n hr).isUnit (retireGram_wires R g)

theorem retireRoot_tensor (hr : 0 < R) (n : ℕ) (A : CMatrix T) :
    Commute (retireRoot T n R) (wordPower n A) :=
  invRoot_commute (retireGram_pos T n hr).isUnit (retireGram_tensor R n A)

theorem retireRoot_cut (T : Type) [Fintype T] [DecidableEq T] (n : ℕ) (hr : 0 < R) :
    Commute (retireRoot T n R) (rowCut T n (R-1)) :=
  (cut_commutes (wires_unitary T n) _ _ (retireRoot_wires hr)).symm

theorem retireRoot_normalize (T : Type) [Fintype T] [DecidableEq T] (n : ℕ) (hr : 0 < R) :
    retireRoot T n R * symTotal (wires T n) R * retireRoot T n R = 1 - rowCut T n (R-1) := by
  have he : retireGram T n R * (1 - rowCut T n (R-1)) = symTotal (wires T n) R := by
    rw [retireGram,Matrix.mul_sub,Matrix.mul_one,Matrix.add_mul,symTotal_cut_zero T n hr,
      zero_add,rowCut_square,add_sub_cancel_right]
  have hs : Commute (retireRoot T n R) (1 - rowCut T n (R-1)) :=
    (Commute.one_right _).sub_right (retireRoot_cut T n hr)
  have hm : retireRoot T n R * retireGram T n R * retireRoot T n R = 1 :=
    invRoot_normalize (retireGram_pos T n hr)
  rw [← he,← Matrix.mul_assoc,Matrix.mul_assoc,← hs.eq,← Matrix.mul_assoc,hm,Matrix.one_mul]

end QuantumSwitch.Accuracy.Optimal.Shared
