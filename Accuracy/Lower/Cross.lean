import QuantumSwitch.Circuits.Kraus

/-!
# Paired Kraus sums with a marked private register

The two Kraus lists carry the same history label. They need not coincide:
we move a mark on one list to the adjoint mark on the other.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower

open Matrix QIT
open scoped ComplexConjugate Kronecker

abbrev Bit := Fin 2
abbrev Qubit := Register.dim 2
abbrev CT := Bit × Bit
abbrev Op := CMatrix Bit
abbrev LocalMap := MatrixMap Bit Bit
abbrev LocalFamily := Bit → Op

section
variable {X Y Z K L R : Type} [Fintype X] [Fintype Y] [Fintype Z]
  [Fintype K] [Fintype L] [Fintype R]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq R]

def cross (U V : K → Matrix Y X ℂ) : MatrixMap X Y where
  toFun ρ := ∑ k, U k * ρ * (V k)ᴴ
  map_add' ρ σ := by simp [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' z ρ := by simp [Finset.smul_sum]

theorem cross_apply (U V : K → Matrix Y X ℂ) (ρ : CMatrix X) :
    cross U V ρ = ∑ k, U k * ρ * (V k)ᴴ := rfl

theorem cross_single (U V : K → Matrix Y X ℂ) (i j : X) (u v : Y) :
    cross U V (Matrix.single i j 1) u v =
      ∑ k, conj (V k v j) * U k u i := by
  rw [cross_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl ?_
  intro k _
  simp [Matrix.mul_apply, Matrix.single, ite_and, mul_comm]

@[simp] theorem cross_self (U : K → Matrix Y X ℂ) : cross U U = MatrixMap.ofKraus U := rfl

@[simp] theorem cross_zero_left (U : K → Matrix Y X ℂ) : cross 0 U = 0 := by
  apply LinearMap.ext; intro ρ; simp [cross_apply]

@[simp] theorem cross_zero_right (U : K → Matrix Y X ℂ) : cross U 0 = 0 := by
  apply LinearMap.ext; intro ρ; simp [cross_apply]

theorem cross_add_left (U V W : K → Matrix Y X ℂ) :
    cross (U + V) W = cross U W + cross V W := by
  apply LinearMap.ext; intro ρ
  simp [cross_apply, Matrix.add_mul, Finset.sum_add_distrib]

theorem cross_add_right (U V W : K → Matrix Y X ℂ) :
    cross U (V + W) = cross U V + cross U W := by
  apply LinearMap.ext; intro ρ
  simp [cross_apply, Matrix.mul_add, Finset.sum_add_distrib]

def joinK (U : K → Matrix Z Y ℂ) (V : L → Matrix Y X ℂ) :
    K × L → Matrix Z X ℂ := fun k => U k.1 * V k.2

theorem cross_join (U V : K → Matrix Z Y ℂ) (W D : L → Matrix Y X ℂ) :
    cross (joinK U W) (joinK V D) = (cross U V).comp (cross W D) := by
  apply LinearMap.ext; intro ρ
  simp only [LinearMap.comp_apply, cross_apply, Fintype.sum_prod_type, joinK,
    Matrix.conjTranspose_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]

def memory (R : Register) (W : LocalFamily) : Bit → CMatrix (Bit × R) :=
  fun i => W i ⊗ₖ (1 : CMatrix R)

theorem cross_memory (R : Register) (U V : LocalFamily) :
    cross (memory R U) (memory R V) =
      MatrixMap.kron (cross U V) (Channel.idChannel R).map := by
  apply MatrixMap.choi_inj
  ext ⟨⟨i,j⟩,b⟩ ⟨⟨k,l⟩,b'⟩
  simp only [MatrixMap.choi, single_prod_eq_kronecker_single,
    MatrixMap.kron_apply_kronecker, cross_apply, memory, Fin.sum_univ_two]
  simp only [Matrix.kronecker, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Matrix.add_kronecker]
  simp [Channel.idChannel, MatrixMap.ofKraus]

theorem cross_sigma {ι : Type} [Fintype ι] {H : ι → Type} [∀ i, Fintype (H i)]
    (U V : ∀ i, H i → Matrix Y X ℂ) :
    cross (fun k : Σ i, H i => U k.1 k.2) (fun k => V k.1 k.2) =
      ∑ i, cross (U i) (V i) := by
  apply LinearMap.ext; intro ρ
  simp only [LinearMap.sum_apply, cross_apply, Fintype.sum_sigma]

end

/-- False denotes |0⟩⟨1|, true its adjoint. -/
def mark (e : Bool) (W : LocalFamily) : LocalFamily := fun i =>
  if e then (if i = 0 then 0 else W 0) else (if i = 0 then W 1 else 0)

theorem cross_mark (e : Bool) (U V : LocalFamily) :
    cross (mark e U) V = cross U (mark (!e) V) := by
  apply LinearMap.ext; intro ρ
  cases e <;> simp [mark, cross_apply, Fin.sum_univ_two]

end QuantumSwitch.Accuracy.Lower
