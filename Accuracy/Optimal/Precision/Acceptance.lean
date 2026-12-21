import Accuracy.Optimal.Precision.Bare

/-!
# The submitted letter lies in the addressed cell's current support
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Shared Gaussian
open scoped MatrixOrder ComplexOrder Kronecker

theorem readGroup_groups (A : Bit → CMatrix (Pair k)) (c : Bit) :
    readGroup k c * groups A = A c * readGroup k c := by
  ext x ⟨d,y⟩
  have hh : (readGroup k c * groups A) x (d,y) = groups A (c,x) (d,y) := by
    simp [readGroup,Matrix.mul_apply,ite_mul]
  rw [hh]
  simp [groups,readGroup,Matrix.mul_apply,mul_ite,ite_and,Finset.sum_ite_irrel,eq_comm]

theorem keepRaw_mul (A B : CMatrix (Record k)) : A * keepRaw B = keepRaw (A*B) := by
  ext x (y|y) <;> simp [Matrix.mul_apply,keepRaw]

def Accepted (Q : CMatrix (Fin k)) (c b : Bit) (A : CMatrix (Record k)) : Prop :=
  ((1 : CMatrix (Fin k)) ⊗ₖ Q) * choosePair c b A = choosePair c b A

theorem accepted_of_group (Q : Bit → CMatrix (Fin k)) (c b : Bit) (A : CMatrix (Record k))
    (h : groups (fun j => factorOn b (Q j)) * A = A) : Accepted (Q c) c b A := by
  rw [Accepted,choosePair,← order_factor b (Q c),Iso.perm_mul]
  congr 1
  rw [← Matrix.mul_assoc,← readGroup_groups (fun j => factorOn b (Q j)) c,
    Matrix.mul_assoc,keepRaw_mul,h]

theorem accepted_id (c b : Bit) (A : CMatrix (Record k)) : Accepted 1 c b A := by
  rw [Accepted,Matrix.one_kronecker_one,Matrix.one_mul]

theorem accepted_take {Q : CMatrix (Fin k)} {c b : Bit} {A : CMatrix (Record k)}
    (h : Accepted Q c b A) :
    Iso.back (choosePair c b A) ((1 : CMatrix (Fin k)) ⊗ₖ Q) =
      (choosePair c b A)ᴴ * choosePair c b A := by
  rw [Iso.back,Matrix.mul_assoc,h]

theorem accepted_damp {Q : CMatrix (Fin k)} {c b : Bit} {A : CMatrix (Record k)}
    (h : Accepted Q c b A) (hq : IsStarProjection Q) (D : CMatrix (Fin k)) :
    Iso.back (choosePair c b A) ((1 : CMatrix (Fin k)) ⊗ₖ (Q * D * Q)) =
      Iso.back (choosePair c b A) ((1 : CMatrix (Fin k)) ⊗ₖ D) := by
  let L := (1 : CMatrix (Fin k)) ⊗ₖ Q
  have he : Lᴴ = L := by
    rw [show L = (1 : CMatrix (Fin k)) ⊗ₖ Q from rfl, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, show Qᴴ = Q from hq.isSelfAdjoint]
  have hd : (1 : CMatrix (Fin k)) ⊗ₖ (Q * D * Q) =
      Iso.back L ((1 : CMatrix (Fin k)) ⊗ₖ D) := by
    rw [Iso.back,he]
    simp only [L,← Matrix.mul_kronecker_mul,Matrix.one_mul]
  rw [hd,← Iso.back_comp,show L * choosePair c b A = choosePair c b A from h]

def bKey (K : ℕ) (c b : Bit) : Key K := if b = 0 then bx K c else byKey K

namespace Setting

variable [NeZero k] [NeZero K] {q R : ℕ} (S : Setting k K q R)
   (D : Bank k K) (h : D.charge R q q)

theorem accept_A (a : Tag K) (r b c : Bit) :
    Accepted ((D (aKey a c b)).active (shrinks (aKey a c b))) c b
      ((S.plan D h).successA S.G S.B (helper a r b)) := by
  apply accepted_of_group
    (fun j => (D (aKey a j b)).alive.Q)
  let E := S.plan D h
  let H := E.branchMatrix (helper a r b)
  have he (j : Bit) :
      factorOn b (D (aKey a j b)).alive.Q * H (angle a j) = H (angle a j) := by
    let Z := D.Px (angle a j) ⊗ₖ D.Py (angle a j)
    have h₀ : Z * H (angle a j) = H (angle a j) := (S.ready D h).all_range _ _
    have h₁ : factorOn b (D (aKey a j b)).alive.Q * Z = Z := by
      unfold Z
      fin_cases b
      · change ((D (aKey a j 0)).alive.Q ⊗ₖ (1 : CMatrix (Fin k))) * _ = _
        rw [← Matrix.mul_kronecker_mul,D.Px_a,Matrix.one_mul]
      · change ((1 : CMatrix (Fin k)) ⊗ₖ (D (aKey a j 1)).alive.Q) * _ = _
        rw [← Matrix.mul_kronecker_mul,D.Py_a,Matrix.one_mul]
    exact (congrArg (factorOn b (D (aKey a j b)).alive.Q * ·) h₀.symm).trans
      (by rw [← Matrix.mul_assoc,h₁,h₀])
  change _ * (ampA K S.B • (groups (fun j => H (angle a j)) * S.G.R)) = _
  rw [Matrix.mul_smul,← Matrix.mul_assoc,groups_mul]
  simp only [he]
  rfl

end Setting

theorem Bank.accept_B (D : Bank k K) (c b : Bit) :
    Accepted ((D (bKey K c b)).active (shrinks (bKey K c b))) c b (successB D.By (some b)) := by
  fin_cases b
  · exact accepted_id _ _ _
  · apply accepted_of_group (fun _ => D.By)
    have h : filterY D.By * filterY D.By = filterY D.By := by
      simp only [filterY,groups_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul]
      simp only [Bank.By,(D (byKey K)).alive.proj.isIdempotentElem.eq]
    change filterY D.By * (bell 3 • filterY D.By) = bell 3 • filterY D.By
    rw [Matrix.mul_smul,h]

end QuantumSwitch.Accuracy.Optimal.Precision
