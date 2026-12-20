import Accuracy.Lower.Encoded.Target
import Accuracy.Lower.Rare.Ideal
import QuantumSwitch.Channels.WireMaps

/-! # Encoded oracles with an arbitrary unknown active channel -/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare.Encoded

open Matrix QIT
open scoped Kronecker

variable {k : ℕ}

abbrev Active (k : ℕ) := Channel (Fin k) (Fin k)
abbrev Index (k : ℕ) := Fin k × Fin k

def operations (A : Active k) (e : Option (Index k)) :=
  e.elim (1 : CMatrix (Fin k)) A.kraus

def canonical (A : Active k) : Branches k (Option (Index k)) where
  active := Option.isSome
  op := operations A
  iso := by
    intro u
    cases u
    · simp [operations]
    · have h := A.tracePreserving
      rw [A.map_eq_ofKraus] at h
      simpa [Fintype.sum_option,operations,MatrixMap.krausAdjoint] using
        MatrixMap.krausAdjoint_one_of_tracePreserving _ h

def oracle (P : Probability) (l : Bit) (A : Active k) :=
  (canonical A).channel P l

/-- A different Kraus purification of the active channel produces the same oracle. -/
def fromKraus {I : Type} [Fintype I] (A : Active k) (L : I → CMatrix (Fin k))
    (h : A.map = MatrixMap.ofKraus L) : Branches k (Option I) where
  active := Option.isSome
  op := fun e => e.elim (1 : CMatrix (Fin k)) L
  iso := by
    intro u
    cases u
    · simp [Fintype.sum_option]
    · have ht := A.tracePreserving
      rw [h] at ht
      simpa [Fintype.sum_option,MatrixMap.krausAdjoint] using
        MatrixMap.krausAdjoint_one_of_tracePreserving _ ht

theorem oracle_map (P : Probability) (l : Bit) (A : Active k) :
    (oracle P l A).map = MatrixMap.ofKraus
      (fun e : Option (Index k) => gate P l e.isSome (operations A e)) := rfl

def activeLinear (k : ℕ) (P : Probability) (l : Bit) : MatrixMap (Fin k) (Code k) where
  toFun M := gate P l true M
  map_add' M N := by simp [gate_tensor,Matrix.kronecker_add]
  map_smul' t M := by simp [gate_tensor,Matrix.kronecker_smul]

theorem fromKraus_eq {I : Type} [Fintype I] (P : Probability) (l : Bit)
    (A : Active k) (L : I → CMatrix (Fin k)) (h : A.map = MatrixMap.ofKraus L) :
    (fromKraus A L h).channel P l = oracle P l A := by
  have he := ofKraus_linear_congr (activeLinear k P l) (h.symm.trans A.map_eq_ofKraus)
  apply Wires.channel_eq_of_map_eq
  apply LinearMap.ext
  intro X
  rw [oracle_map]
  have hX := DFunLike.congr_fun he X
  simp only [activeLinear,MatrixMap.ofKraus,LinearMap.coe_mk,AddHom.coe_mk] at hX
  simp only [Branches.channel,Branches.kraus,fromKraus,operations,MatrixMap.ofKraus,
    LinearMap.coe_mk,AddHom.coe_mk,Fintype.sum_option,Option.elim_none,Option.elim_some,
    Option.isSome_none,Option.isSome_some,hX]

def coefficient (P : Probability) (J : Mask) (S : Mask) := P.coefficient S J

theorem label_order (P : Probability) (a b : Bool) :
    labelGate P 1 b * labelGate P 0 a = wr (a,b) (coefficient P (a,b)) ∧
    labelGate P 0 a * labelGate P 1 b = wr (a,b) (coefficient P (a,b)) := by
  have calc_order (l m : Bit) (u v : Bool) (y x : Label) :
      (labelGate P m v * labelGate P l u) y x =
        if flips (mark m v) (flips (mark l u) x) = y then
          (P.amplitude (enabled m x.1) v : ℂ) * P.amplitude (enabled l x.1) u else 0 := by
    rw [Matrix.mul_apply,Finset.sum_eq_single (flips (mark l u) x)]
    · rw [labelGate,labelGate,Matrix.of_apply,Matrix.of_apply,ite_eq_left rfl,ite_mul,zero_mul]
      rfl
    · intro t _ ht
      rw [labelGate,labelGate,Matrix.of_apply,Matrix.of_apply,ite_eq_right (Ne.symm ht),mul_zero]
    · simp
  constructor <;> ext y x <;> rw [calc_order] <;>
    simp [wr,coefficient,Probability.coefficient,enabled,flips,mark,mul_comm,eq_comm]

theorem switched (P : Probability) (a b : Bool) (M N : CMatrix (Fin k)) :
    switchOp (gate P 0 a M) (gate P 1 b N) =
      dress (a,b) (coefficient P (a,b)) (switchOp M N) := by
  ext ⟨u,y,i⟩ ⟨v,x,j⟩
  rw [gate_tensor,gate_tensor,switchOp_apply,dress_apply,switchOp_apply,
    ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
    (label_order P a b).1,(label_order P a b).2]
  simp only [Matrix.kroneckerMap_apply,wr,Matrix.of_apply]
  split_ifs <;> simp

theorem ideal_oracle (P : Probability) (A B : Active k) :
    (qSwitch (oracle P 0 A) (oracle P 1 B)).map = MatrixMap.ofKraus
      (fun e : Option (Index k) × Option (Index k) =>
        dress (e.1.isSome,e.2.isSome) (coefficient P (e.1.isSome,e.2.isSome))
          (switchOp (operations A e.1) (operations B e.2))) := by
  rw [qSwitch_map_eq_ofKraus _ _ (oracle_map P 0 A) (oracle_map P 1 B)]
  simp_rw [switched]

end QuantumSwitch.Accuracy.Lower.Rare.Encoded
