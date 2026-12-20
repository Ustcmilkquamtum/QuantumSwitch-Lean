import QuantumSwitch.Young.Sectors
import QuantumSwitch.Stinespring.Yoshida.Permutation

/-! # Young projections on words of length n -/

open Equiv QIT Matrix
open scoped Classical ComplexOrder MatrixOrder
noncomputable section
namespace QuantumSwitch.Young

variable (T : Type) [Fintype T] [DecidableEq T] (n : ℕ)

def wires : Perm (Fin n) →* CMatrix (Words n T) where
  toFun := Yoshida.op (Yoshida.permutations T n)
  map_one' := Yoshida.op_one _
  map_mul' := Yoshida.op_mul _

theorem wires_unitary : UnitaryRep (wires T n) := fun g => (Yoshida.op_inv _ g).symm

def schur (μ : YoungDiagram) : CMatrix (Words n T) := sector (wires_unitary T n) μ

def rowCut (k : ℕ) : CMatrix (Words n T) :=
  cut (wires_unitary T n) (fun z => (shapeOf z).rowLen 0 ≤ k)

def colCut (k : ℕ) : CMatrix (Words n T) :=
  cut (wires_unitary T n) (fun z => (shapeOf z).colLen 0 ≤ k)

variable {n T}

theorem wires_apply (g : Perm (Fin n)) (x y : Words n T) :
    wires T n g x y = if x = y ∘ g.symm then 1 else 0 := Yoshida.perm_entry g x y

theorem wires_swap (i j : Fin n) (x y : Words n T) :
    S (wires T n) i j x y = if x = y ∘ swap i j then 1 else 0 := wires_apply _ _ _

theorem wires_mul (g : Perm (Fin n)) (v : Words n T → ℂ) (w : Words n T) :
    (wires T n g *ᵥ v) w = v (w ∘ g) := by
  change (∑ a, wires T n g w a * v a) = _
  have he (a : Words n T) : w = a ∘ g.symm ↔ w ∘ g = a := by
    constructor
    · rintro rfl
      ext i
      simp
    · rintro rfl
      ext i
      simp
  simp [wires_apply, he]

variable (T n)

theorem schur_adjoint (μ : YoungDiagram) : (schur T n μ)ᴴ = schur T n μ := sector_adjoint _ _

theorem schur_square (μ : YoungDiagram) : schur T n μ * schur T n μ = schur T n μ :=
  sector_square _ _

theorem schur_orthogonal {μ ν : YoungDiagram} (h : μ ≠ ν) :
    schur T n μ * schur T n ν = 0 := sector_orthogonal _ h

theorem schur_sum : ∑ μ ∈ shapes n, schur T n μ = 1 := sector_sum _

theorem schur_omega (μ : YoungDiagram) :
    Ω (wires T n) * schur T n μ = (total μ : ℂ) • schur T n μ := omega_sector _ _

theorem schur_perm (μ : YoungDiagram) (g : Perm (Fin n)) :
    Commute (schur T n μ) (wires T n g) := sector_perm _ _ _

theorem rowCut_adjoint (k : ℕ) : (rowCut T n k)ᴴ = rowCut T n k := cut_adjoint _ _

theorem rowCut_square (k : ℕ) : rowCut T n k * rowCut T n k = rowCut T n k := cut_square _ _

theorem rowCut_sum (k : ℕ) : rowCut T n k =
    ∑ μ ∈ (shapes n).filter (fun μ => μ.rowLen 0 ≤ k), schur T n μ := by
  apply ext_joint (wires_unitary T n)
  intro x v hv e
  have hx : Weight (wires T n) x := ⟨v,hv,e⟩
  rw [rowCut, cut_apply _ _ e, sum_mulVec]
  simp_rw [schur, fun μ => sector_apply (wires_unitary T n) μ e]
  change (if (diagram x).rowLen 0 ≤ k then v else 0) = _
  simp [hx.size (wires_unitary T n)]

theorem rowCut_perm (k : ℕ) (g : Perm (Fin n)) :
    Commute (rowCut T n k) (wires T n g) := by
  unfold Commute SemiconjBy
  rw [rowCut_sum, Matrix.sum_mul, Matrix.mul_sum]
  exact Finset.sum_congr rfl (fun μ _ => schur_perm T n μ g)

variable {T n}
variable {F : Type} [Fintype F] [DecidableEq F]

theorem wires_natural (D : Matrix (Words n F) (Words n T) ℂ)
    (hd : ∀ g, wires F n g * D = D * wires T n g) (i : Fin n) :
    X (wires F n) i * D = D * X (wires T n) i := by
  rw [X, X, Matrix.sum_mul, Matrix.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => hd _)

theorem schur_natural (D : Matrix (Words n F) (Words n T) ℂ)
    (hd : ∀ g, wires F n g * D = D * wires T n g) (μ : YoungDiagram) :
    schur F n μ * D = D * schur T n μ :=
  spectral_natural (wires_unitary T n) (wires_unitary F n) D (wires_natural D hd)
    (fun z => if shapeOf z = μ then 1 else 0)

theorem rowCut_natural (D : Matrix (Words n F) (Words n T) ℂ)
    (hd : ∀ g, wires F n g * D = D * wires T n g) (k : ℕ) :
    rowCut F n k * D = D * rowCut T n k := by
  rw [rowCut_sum, rowCut_sum, Matrix.sum_mul, Matrix.mul_sum]
  exact Finset.sum_congr rfl (fun μ _ => schur_natural D hd μ)

theorem schur_tensor (μ : YoungDiagram) (n : ℕ) (A : CMatrix T) :
    Commute (schur T n μ) (Words.tensor (fun _ : Fin n => A)) :=
  schur_natural _ (fun g => Yoshida.perm_tensor_commute g A) μ

end QuantumSwitch.Young
