import Accuracy.Optimal.Moments.Shear
import Accuracy.Optimal.Moments.GaussBound
import Accuracy.Optimal.Moments.Lie

/-! # Ordered transfers of one selected direction -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open Matrix QIT Shared Lower Lower.Frame Gaussian
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Axes
variable {k : ℕ} (u : Axes k) (n : ℕ) (X : Type) [Fintype X] [DecidableEq X] (c e : Bit)

def transfer (p : Fin k × Fin k) : CMatrix (Tape k n × X) :=
  letters n X (u.unitOp (c,p.1) (e,p.2))

theorem transfer_commute (h : c ≠ e) (p r : Fin k × Fin k) :
    Commute (u.transfer n X c e p) (u.transfer n X c e r) := by
  apply letters_commute
  unfold Commute SemiconjBy
  simp [unitOp_mul,Ne.symm h]

theorem transfer_bracket (p r : Fin k × Fin k) :
    u.transfer n X c e p * (u.transfer n X c e r)ᴴ -
      (u.transfer n X c e r)ᴴ * u.transfer n X c e p =
    (if p.2 = r.2 then u.transfer n X c c (p.1,r.1) else 0) -
    (if r.1 = p.1 then u.transfer n X e e (r.2,p.2) else 0) := by
  simp only [transfer,letters_adjoint,unitOp_adjoint,letters_lie,unitOp_mul,map_sub,
    Prod.mk.injEq,true_and,apply_ite (letters n X),map_zero]

theorem place_scale (A : CMatrix (Data k)) (z : ℂ) :
    u.place (z • A) = z • u.place A := by
  rw [place,place,Matrix.mul_smul,Matrix.smul_mul]

theorem place_off (Z : CMatrix (Fin k)) :
    u.place (off c e Z) = ∑ i, ∑ j, Z i j • u.unitOp (c,i) (e,j) := by
  rw [place_units]
  simp only [Fintype.sum_prod_type,off_entry,ite_and,ite_smul,zero_smul,Finset.sum_ite_irrel,
    Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

omit [Fintype X] in
theorem transfer_sum (z : Fin k × Fin k → ℂ) :
    Column.random (u.transfer n X c e) z = letters n X (u.place (off c e (array z))) := by
  rw [place_off]
  simp only [Column.random,Fintype.sum_prod_type,transfer,map_sum,map_smul,array,Matrix.of_apply]

theorem transfer_flow (h : c ≠ e) (z : Fin k × Fin k → ℂ) :
    Flow (fun t : ℂ => u.act n X (1+t • off c e (array z)))
      (Column.random (u.transfer n X c e) z) := by
  rw [transfer_sum]
  simp only [act,represent_add,represent_one,place_scale]
  have he : u.place (off c e (array z)) * u.place (off c e (array z)) = 0 := by
    rw [place_mul,off_sq c e h]
    simp [place]
  exact ((Flow.shear _ he).tensorPower n).tensor_right X

end Axes

namespace Chain
variable {k q : ℕ} [NeZero k] {P : Chain k q} {A : ℝ}

theorem Controlled.shears (h : P.Controlled A) (ha : 1 ≤ A) (hl : 1 ≤ load q k)
    (u : Axes k) (V : Basis k) (s : Fin (q+1)) {c e : Bit} (hne : c ≠ e) :
    Column.Shears (u.transfer s.val (P.X s) c e) (P.state V s) (A*load q k) (Real.exp k) := by
  have ha' : 0 < A := by linarith
  have hl' : 0 < load q k := by linarith
  have hη : 0 < 1/(A*load q k) := by positivity
  have he : 1/(A*load q k) ≤ 1/A := by
    gcongr
    exact le_mul_of_one_le_right ha'.le hl
  intro z
  refine ⟨_,u.transfer_flow s.val (P.X s) c e hne z,fun t ht => ?_⟩
  obtain ⟨B,hb,hg⟩ := shear_small c e hne (array z) t ((le_div_iff₀' (by positivity)).mpr ht)
  apply (h.exponential u V hη he s _ hb hg).trans_eq
  congr 1
  field_simp

theorem Controlled.mass (h : P.Controlled A) (ha : 1 ≤ A) (hl : 1 ≤ load q k)
    (u : Axes k) (V : Basis k) (s : Fin (q+1)) {c e : Bit} (hne : c ≠ e) {m : ℕ} (hm : 0 < m) :
    Column.mass (u.transfer s.val (P.X s) c e) m (P.state V s) ≤
      (4 * (m : ℝ)^2 * (A*load q k))^m * (9^(4*k) * Real.exp k) := by
  have hp : 0 < A * load q k := mul_pos (by linarith) (by linarith)
  exact Column.mass_le _ _ hp (Real.exp_pos _).le (h.shears ha hl u V s hne)
    (u.transfer_commute _ _ _ _ hne) hm

end Chain
end QuantumSwitch.Accuracy.Optimal.Moments
