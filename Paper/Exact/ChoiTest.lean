import Paper.Exact.Causal
import QuantumSwitch.Circuits.Kraus
import QuantumSwitch.Channels.Switch

/-!
# From complete matrix maps to Choi pairings

The bilinear amplitudes are tested after inserting one Kraus matrix in
each slot. Both functionals act on the full control and target.
-/

noncomputable section
namespace QuantumSwitch.Paper.Exact

open QIT QuantumSwitch.Circuit
open scoped Matrix ComplexConjugate

abbrev CT := Bit × Bit
abbrev ProcessMap := MatrixMap CT CT

def unitaryChannel {T : Type} [Fintype T] [DecidableEq T]
    (U : CMatrix T) (hU : Uᴴ * U = 1) : Channel T T where
  map := ad U
  completelyPositive := MatrixMap.ofKraus_completelyPositive _
  tracePreserving := by
    intro X
    rw [ad_apply, Matrix.trace_mul_cycle, hU, Matrix.one_mul]
  mapsPositive := MatrixMap.ofKraus_mapsPositive _

def atChoi (F H : P →ₗ[ℂ] ℂ) : ProcessMap →ₗ[ℂ] ℂ where
  toFun M := ∑ u : CT × CT, ∑ v : CT × CT,
    conj (F (Matrix.single u.2 u.1 1)) * H (Matrix.single v.2 v.1 1) *
      MatrixMap.choi M v u
  map_add' A B := by
    simp [MatrixMap.choi, mul_add, Finset.sum_add_distrib]
  map_smul' z A := by
    simp only [MatrixMap.choi, LinearMap.smul_apply, Matrix.smul_apply, RingHom.id_apply,
      smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem eval_full (F : P →ₗ[ℂ] ℂ) (X : P) :
    F X = ∑ u : CT × CT, X u.2 u.1 * F (Matrix.single u.2 u.1 1) := by
  have hX : X = ∑ u : CT × CT, X u.2 u.1 • Matrix.single u.2 u.1 (1 : ℂ) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simpa using Matrix.matrix_eq_sum_single X
  conv_lhs => rw [hX]
  simp only [map_sum, map_smul, smul_eq_mul]

theorem choi_ad_entry (X : P) (u v : CT × CT) :
    MatrixMap.choi (ad X) v u = X v.2 v.1 * conj (X u.2 u.1) := by
  rw [ad, MatrixMap.choi_ofKraus, Fintype.sum_unique]
  rfl

theorem atChoi_ad (F H : P →ₗ[ℂ] ℂ) (X : P) : atChoi F H (ad X) = test F H X := by
  change (∑ u : CT × CT, ∑ v : CT × CT,
    conj (F (Matrix.single u.2 u.1 1)) * H (Matrix.single v.2 v.1 1) *
      MatrixMap.choi (ad X) v u) = _
  rw [test, eval_full F X, eval_full H X, map_sum, Fintype.sum_mul_sum]
  simp only [choi_ad_entry, map_mul]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  ring

theorem sum_ad {T : Type} [Fintype T] [DecidableEq T]
    {K : Type} [Fintype K] (g : K → CMatrix T) :
    ∑ k, ad (g k) = MatrixMap.ofKraus g := by
  apply LinearMap.ext
  intro X
  simp only [LinearMap.sum_apply, ad_apply, MatrixMap.ofKraus, LinearMap.coe_mk, AddHom.coe_mk]

theorem sum_test {K : Type} [Fintype K] (F H : P →ₗ[ℂ] ℂ) (g : K → P) :
    ∑ k, test F H (g k) = atChoi F H (MatrixMap.ofKraus g) := by
  rw [← sum_ad, map_sum]
  simp only [atChoi_ad]

theorem switchOp_eq (U V : Q) : switchOp U V = switched U V := by
  ext ⟨f,u⟩ ⟨p,t⟩
  by_cases hf : f = 0 <;> simp [switched, diagOp, hf]

theorem ad_one_map {T : Type} [Fintype T] [DecidableEq T] :
    ad (1 : CMatrix T) = (Channel.idChannel T).map := rfl

theorem unitary_switch {A B : Channel Bit Bit} {U V : Q}
    (hA : A.map = ad U) (hB : B.map = ad V) :
    (qSwitch A B).map = ad (switched U V) := by
  rw [qSwitch_map_eq_ofKraus A B (K := fun _ : Unit => U) (L := fun _ : Unit => V) hA hB]
  apply LinearMap.ext
  intro X
  rw [ad_apply]
  simp [MatrixMap.ofKraus, switchOp_eq]

@[simp] theorem switched_id_left (V : Q) : switched 1 V = common V := by
  simp [switched, common]

@[simp] theorem switched_id_right (U : Q) : switched U 1 = common U := by
  simp [switched, common]

end QuantumSwitch.Paper.Exact
