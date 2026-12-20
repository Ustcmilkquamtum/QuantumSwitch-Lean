import QuantumSwitch.Young.Descent

/-!
# Compressing the one-box rule

The two intertwiners are a normalized insertion and its unnormalized
adjoint. Only their contraction on the identity and on the last swap is
needed. The hypotheses make no assumption on multiplicities.
-/

open Matrix Equiv
noncomputable section
namespace QuantumSwitch.Young

variable {n d : ℕ} {E F : Type} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
  {ρ : Perm (Fin (n+1)) →* Matrix F F ℂ} {σ : Perm (Fin n) →* Matrix E E ℂ}

structure Compression (h : UnitaryRep ρ) (k : UnitaryRep σ) (d : ℕ) where
  L : Matrix F E ℂ
  R : Matrix E F ℂ
  left : ∀ g, ρ (fixLast n g) * L = L * σ g
  right : ∀ g, σ g * R = R * ρ (fixLast n g)
  unit : R * L = (d : ℝ) • (1 : Matrix E E ℂ)
  swap : ∀ (i : Fin n), R * S ρ i.castSucc (Fin.last n) * L = 1

namespace Compression

variable {h : UnitaryRep ρ} {k : UnitaryRep σ} (C : Compression h k d)
  {μ ν : YoungDiagram}

def block (ν : YoungDiagram) : Matrix E E ℂ := C.R * sector h ν * C.L

theorem block_perm (ν : YoungDiagram) (g : Perm (Fin n)) :
    Commute (C.block ν) (σ g) := by
  unfold Commute SemiconjBy block
  rw [Matrix.mul_assoc, ← C.left, Matrix.mul_assoc, ← Matrix.mul_assoc (sector h ν),
    (sector_perm h _ _).eq, Matrix.mul_assoc (ρ _), ← Matrix.mul_assoc C.R, ← C.right]
  simp only [Matrix.mul_assoc]

theorem vanishes (hn : ¬Branch μ ν) :
    C.block ν * sector k μ = 0 := by
  have h₀ := map_orthogonal h μ ν k C.L C.left hn
  rw [block,Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc (sector h ν),
    h₀,Matrix.mul_zero]

theorem block_sum (hn : μ.card = n) (hd : μ.colLen 0 ≤ d) :
    ∑ i ∈ higher μ d, C.block (grow μ i) * sector k μ = (d : ℝ) • sector k μ := by
  rw [sum_higher hn hd (fun ν => C.block ν * sector k μ)
    (fun _ hn' => C.vanishes hn'), ← Matrix.sum_mul]
  simp only [block,← Matrix.sum_mul,← Matrix.mul_sum,sector_sum,Matrix.mul_one,C.unit,
    Matrix.smul_mul,Matrix.one_mul]

theorem right_X (i : Fin n) : X σ i * C.R = C.R * X ρ i.castSucc := by
  rw [← subgroup_X]
  exact lift_X (ρ := subgroup ρ) (σ := σ) C.R (fun i j => C.right (Equiv.swap i j)) i

end Compression

theorem int_smul {I J : Type} (z : ℤ) (A : Matrix I J ℂ) :
    (z : ℂ) • A = (z : ℝ) • A := by
  ext i j
  simp [Complex.real_smul]

omit [Fintype E] [DecidableEq E] in
/-- Contraction of the adjacent-transposition relation between two eigenspaces. -/
theorem sandwich {x y : ℝ} {U : Matrix E F ℂ} {V : Matrix F E ℂ}
    {X Y S : Matrix F F ℂ} (he : S * X = 1 + Y * S)
    (hx : X * V = x • V) (hy : U * Y = y • U) (hne : x ≠ y) :
    U * S * V = (x - y)⁻¹ • (U * V) := by
  have ht : (x-y) • (U * S * V) = U * V := by
    rw [sub_smul, sub_eq_iff_eq_add]
    calc
      x • (U * S * V) = U * (S * X) * V := by
        rw [Matrix.mul_assoc U (S * X),Matrix.mul_assoc S,hx,
          Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_assoc]
      _ = U * V + y • (U * S * V) := by
        rw [he,Matrix.mul_add,Matrix.mul_one,← Matrix.mul_assoc U Y,hy,
          Matrix.smul_mul,Matrix.add_mul,Matrix.smul_mul]
  rw [← ht, inv_smul_smul₀ (sub_ne_zero.mpr hne)]

end QuantumSwitch.Young
