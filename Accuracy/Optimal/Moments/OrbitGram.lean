import Accuracy.Optimal.Moments.Degrees
import QuantumSwitch.Stinespring.Yoshida.Schur

/-!
# Commutation of the Haar coefficient Gram matrix

The equal-degree block is a Haar twirl of a matrix unit. Schur--Weyl
duality identifies it with an element of the span of permutations.
It consequently commutes with arbitrary complex tensor powers and
their infinitesimal generators.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments
open Matrix QIT Shared MeasureTheory
open scoped ComplexConjugate

variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T] {n : ℕ}

def entryGram (a c : Words n T) (V : Haar.Frame T) : CMatrix (Words n T) :=
  (power n V.val)ᴴ * Matrix.single a c 1 * power n V.val

omit [Nonempty T] in
theorem entryGram_apply (a b c d : Words n T) (V : Haar.Frame T) :
    entryGram a c V b d = conj (cell a b V) * cell c d V := by
  simp [entryGram,cell,Matrix.mul_apply,Matrix.single_apply,ite_and,mul_ite,ite_mul]

theorem entryGram_int (a c : Words n T) :
    intMat unitaryHaarMeasure (entryGram a c) := by
  intro b d
  simp_rw [entryGram_apply]
  exact Haar.integrable ((cell_regular a b).continuous.star.mul (cell_regular c d).continuous)

def orbitGram (a c : Words n T) := meanMat unitaryHaarMeasure (entryGram a c)

theorem orbitGram_apply (a b c d : Words n T) :
    orbitGram a c b d = Haar.pairing (cell a b) (cell c d) := by
  simp only [orbitGram,meanMat_apply,entryGram_apply,Haar.pairing]

omit [Nonempty T] in
theorem entryGram_rotate (a c : Words n T) (V W : Haar.Frame T) :
    entryGram a c (V*W) = (power n W.val)ᴴ * entryGram a c V * power n W.val := by
  unfold entryGram
  change (power n (V.val*W.val))ᴴ * _ * power n (V.val*W.val) = _
  rw [← power_mul,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem orbitGram_rotate (a c : Words n T) (W : Haar.Frame T) :
    (power n W.val)ᴴ * orbitGram a c * power n W.val = orbitGram a c := by
  rw [orbitGram,← meanMat_left (entryGram_int _ _),
    ← meanMat_right ((entryGram_int _ _).left _)]
  ext b d
  simp only [meanMat_apply,← entryGram_rotate]
  exact Haar.right_invariant (fun V => entryGram a c V b d) W

theorem orbitGram_perm (a c : Words n T) :
    orbitGram a c ∈ Yoshida.algebra (Yoshida.permutations T n) := by
  apply Yoshida.schur
  intro W
  change orbitGram a c * power n W.val = power n W.val * orbitGram a c
  have h : W.val * W.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp W.property
  have e := congrArg (power n W.val * ·) (orbitGram_rotate a c W)
  simpa only [← Matrix.mul_assoc,power_adjoint,power_mul,h,power_one,Matrix.one_mul] using e

theorem orbitGram_commute (a c : Words n T) (B : CMatrix (Words n T))
    (hb : ∀ g : Equiv.Perm (Fin n), Commute (Young.wires T n g) B) :
    Commute (orbitGram a c) B := by
  have h := orbitGram_perm a c
  generalize orbitGram a c = G at h ⊢
  induction h using Submodule.span_induction with
  | mem Y hY =>
    obtain ⟨g,rfl⟩ := hY
    exact hb g
  | zero => exact Commute.zero_left _
  | add X Y _ _ hX hY => exact hX.add_left hY
  | smul r X _ hx =>
    unfold Commute SemiconjBy
    rw [Matrix.smul_mul,Matrix.mul_smul,hx.eq]

theorem orbitGram_power (a c : Words n T) (A : CMatrix T) :
    Commute (orbitGram a c) (power n A) :=
  orbitGram_commute _ _ _ fun g => Yoshida.perm_tensor_commute g A

theorem orbitGram_op (a c : Words n T) (A : CMatrix T) :
    Commute (orbitGram a c) (collectiveOp n A) :=
  orbitGram_commute _ _ _ fun g => wires_collective g A

end QuantumSwitch.Accuracy.Optimal.Moments
