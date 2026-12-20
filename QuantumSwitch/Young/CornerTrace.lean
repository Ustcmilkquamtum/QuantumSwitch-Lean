import QuantumSwitch.Young.Compression

/-! # The contraction equation at a removable corner -/

open Equiv Matrix
noncomputable section
namespace QuantumSwitch.Young

variable {n d i j : ℕ} {E F : Type} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
  {ρ : Perm (Fin (n+2)) →* Matrix F F ℂ} {σ : Perm (Fin (n+1)) →* Matrix E E ℂ}
  {h : UnitaryRep ρ} {k : UnitaryRep σ} {μ : YoungDiagram}

def pair (k : UnitaryRep σ) (μ : YoungDiagram) (j : ℕ) : Matrix E E ℂ :=
  sector k μ * sector k.subgroup (shrink μ j)

theorem pair_sector (k : UnitaryRep σ) (μ : YoungDiagram) (j : ℕ) :
    pair k μ j * sector k μ = pair k μ j := by
  rw [pair, Matrix.mul_assoc, (subgroup_sector_commutes _ _ _).eq,
    ← Matrix.mul_assoc,sector_square]

theorem pair_commute (k : UnitaryRep σ) (μ : YoungDiagram) (j : ℕ)
    {B : Matrix E E ℂ} (hb : ∀ g, Commute B (σ g)) : Commute (pair k μ j) B :=
  Commute.mul_left (cut_commutes k _ _ hb)
    (cut_commutes k.subgroup _ _ (fun g => hb (fixLast n g)))

theorem pair_X (k : UnitaryRep σ) (hj : Down μ j) :
    pair k μ j * X σ (Fin.last n) = exitNode μ j • pair k μ j := by
  have ha := add_shrink hj
  have hp : (pair k μ j)ᴴ = pair k μ j := by
    rw [pair,conjTranspose_mul,sector_adjoint,sector_adjoint,
      (subgroup_sector_commutes _ _ _).eq]
  have hx : X σ (Fin.last n) * pair k μ j =
      ((total μ - total (shrink μ j) : ℤ) : ℂ) • pair k μ j :=
    restriction_X k (shrink μ j) μ
  have ht := congrArg Matrix.conjTranspose hx
  rw [conjTranspose_mul, hp, (k.x _).eq, conjTranspose_smul, hp, star_intCast,
    int_smul, ha.exitNode] at ht
  exact ht

namespace Compression

variable (C : Compression h k d)

def swapBlock (μ ν : YoungDiagram) (j : ℕ) : Matrix E E ℂ :=
  pair k μ j * C.R * S ρ (Fin.last n).castSucc (Fin.last (n+1)) *
    (sector h ν * C.L * sector k μ)

theorem swapBlock_value (hi : Up μ i) (hj : Down μ j) :
    C.swapBlock μ (grow μ i) j =
      (node μ i - exitNode μ j)⁻¹ • (C.block (grow μ i) * pair k μ j) := by
  have hy : pair k μ j * C.R * X ρ (Fin.last n).castSucc =
      exitNode μ j • (pair k μ j * C.R) := by
    rw [Matrix.mul_assoc,← C.right_X,← Matrix.mul_assoc,pair_X k hj,Matrix.smul_mul]
  have hx := map_X h μ (grow μ i) k C.L C.left
  rw [int_smul, (add_grow hi).node] at hx
  have he : pair k μ j * C.R * (sector h (grow μ i) * C.L * sector k μ) =
      C.block (grow μ i) * pair k μ j := by
    calc
      _ = pair k μ j * C.block (grow μ i) * sector k μ := by
        simp only [block,Matrix.mul_assoc]
      _ = _ := by rw [(pair_commute k _ _ (C.block_perm _)).eq, Matrix.mul_assoc, pair_sector]
  rw [swapBlock, sandwich (adjacent' ρ (i := (Fin.last n).castSucc)
      (j := Fin.last (n+1)) rfl) hx hy (hj.disjoint i),he]

theorem swapBlock_sum (hn : μ.card = n+1) (hd : μ.colLen 0 ≤ d) (j : ℕ) :
    ∑ i ∈ higher μ d, C.swapBlock μ (grow μ i) j = pair k μ j := by
  have hz (ν : YoungDiagram) (hb : ¬Branch μ ν) : C.swapBlock μ ν j = 0 := by
    rw [swapBlock, map_orthogonal h _ _ k C.L C.left hb, Matrix.mul_zero]
  rw [sum_higher hn hd (fun ν => C.swapBlock μ ν j) hz]
  simp only [swapBlock,← Matrix.mul_sum,← Matrix.sum_mul,sector_sum,Matrix.one_mul]
  rw [← Matrix.mul_assoc,Matrix.mul_assoc (pair k μ j * C.R), Matrix.mul_assoc (pair k μ j),
    ← Matrix.mul_assoc C.R,C.swap,Matrix.mul_one,pair_sector]

end Compression
end QuantumSwitch.Young
