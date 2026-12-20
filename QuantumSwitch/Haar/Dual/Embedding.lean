import QuantumSwitch.Haar.Dual.Close
import QuantumSwitch.Haar.ShapeMean

/-!
# Adding a new letter to the alphabet
-/

open Matrix QIT Finset Equiv
open scoped ComplexOrder MatrixOrder Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar.Dual
open Young

variable {T A : Type} [Fintype T] [DecidableEq T] [Fintype A] [DecidableEq A]
  {n d : ℕ}

def letters (T : Type) : T ↪ Option T := ⟨some, fun _ _ h => Option.some.inj h⟩

def pad (n : ℕ) (x : Words n T) : Words n (Option T) := some ∘ x

def restrict (M : CMatrix (Words n (Option T))) : CMatrix (Words n T) :=
  M.submatrix (pad n) (pad n)

variable (ι : A ↪ T)

omit [Fintype T] [Fintype A] [DecidableEq A] in
theorem include_entry (x : Words n T) (y : Words n A) :
    includeWord ι n x y = if x = ι ∘ y then 1 else 0 := rfl

omit [Fintype A] in
theorem include_iso (n : ℕ) : (includeWord ι n)ᴴ * includeWord ι n = 1 := by
  ext x y
  have he : ι ∘ y = ι ∘ x ↔ x = y :=
    ⟨fun h => funext fun i => ι.injective (congrFun h i).symm, fun h => by rw [h]⟩
  simp [Matrix.one_apply, Matrix.mul_apply, include_entry, apply_ite, he,
    eq_comm (a := x) (b := y)]

omit [Fintype A] [DecidableEq A] in
theorem include_compress (M : CMatrix (Words n T)) :
    (includeWord ι n)ᴴ * M * includeWord ι n =
      M.submatrix (fun x => ι ∘ x) (fun x => ι ∘ x) := by
  ext x y
  simp [Matrix.mul_apply, include_entry, ite_mul, apply_ite]

theorem include_offset (n d : ℕ) :
    offset T n d * includeWord ι (n+1) = includeWord ι (n+1) * offset A n d := by
  simp only [offset, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul, Matrix.mul_one, wires_natural (includeWord ι (n+1)) (include_natural ι)]

theorem include_inverse (hd : n < d) :
    inverse T n d * includeWord ι (n+1) = includeWord ι (n+1) * inverse A n d := by
  rw [← Matrix.one_mul (includeWord ι (n+1) * inverse A n d),
    ← inverse_left (T := T) hd, Matrix.mul_assoc, ← Matrix.mul_assoc (offset T n d),
    include_offset, Matrix.mul_assoc, inverse_right hd, Matrix.mul_one]

theorem restrict_formula (M : CMatrix (Words n (Option T))) :
    restrict M = (includeWord (letters T) n)ᴴ * M * includeWord (letters T) n :=
  (include_compress (letters T) M).symm

theorem restrict_inverse (hd : n < d) :
    restrict (inverse (Option T) n d) = inverse T n d := by
  rw [restrict_formula, Matrix.mul_assoc, include_inverse _ hd, ← Matrix.mul_assoc,
    include_iso, Matrix.one_mul]

theorem restrict_schur (μ : YoungDiagram) :
    restrict (schur (Option T) n μ) = schur T n μ := by
  rw [restrict_formula, Matrix.mul_assoc, include_schur, ← Matrix.mul_assoc, include_iso,
    Matrix.one_mul]

theorem restrict_right (M : CMatrix (Words n (Option T))) (μ : YoungDiagram) :
    restrict M * schur T n μ = restrict (M * schur (Option T) n μ) := by
  rw [restrict_formula, restrict_formula, Matrix.mul_assoc, ← include_schur]
  simp only [Matrix.mul_assoc]

def full (M : CMatrix (Space (Option T) n)) : CMatrix (Space T n) :=
  M.submatrix (fun p => (some p.1,pad n p.2)) (fun p => (some p.1,pad n p.2))

def fresh (M : CMatrix (Space (Option T) n)) : CMatrix (Words n T) :=
  M.submatrix (fun x => (none,pad n x)) (fun x => (none,pad n x))

omit [Fintype T] [DecidableEq T] in
theorem pad_snoc (a : T) (x : Words n T) :
    pad (n+1) (snoc a x) = snoc (some a) (pad n x) := by
  ext i
  induction i using Fin.lastCases <;> simp [pad]

theorem full_leg (M : CMatrix (Words (n+1) (Option T))) :
    full (leg M) = leg (restrict M) := by
  ext ⟨a,x⟩ ⟨b,y⟩
  simp only [full, leg_apply, Matrix.submatrix_apply, restrict, pad_snoc]

omit [DecidableEq T] in
theorem fresh_close (M : CMatrix (Space (Option T) n)) :
    fresh M = restrict (close M) - close (full M) := by
  ext x y
  simp only [fresh, restrict, full, Matrix.sub_apply, Matrix.submatrix_apply, close_apply,
    Fintype.sum_option]
  abel

end QuantumSwitch.Haar.Dual
