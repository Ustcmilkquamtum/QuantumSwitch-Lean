import Accuracy.Optimal.Precision.RecordChain

/-!
# Chronological composition of private records

The incoming and outgoing words have one letter per pair of calls.
The matrix entry rule retains the full private amplitude at each cut,
including any unobserved apparatus branches in the live register.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}

open scoped Kronecker

abbrev Path (U : Type) (n : ℕ) := Fin n → U

namespace Path

def snoc (U : Type) (n : ℕ) : U × Path U n ≃ Path U (n+1) :=
  Fin.snocEquiv (fun _ : Fin (n+1) => U)

def drop {U : Type} {n : ℕ} (x : Path U (n+1)) : Path U n :=
  fun i => x i.castSucc

@[simp] theorem drop_snoc {U : Type} {n : ℕ} (x : Path U n) (y : U) :
    drop (snoc U n (y,x)) = x := by
  exact congrArg Prod.snd ((snoc U n).symm_apply_apply (y,x))

@[simp] theorem last_snoc {U : Type} {n : ℕ} (x : Path U n) (y : U) :
    snoc U n (y,x) (Fin.last n) = y := by
  exact congrArg Prod.fst ((snoc U n).symm_apply_apply (y,x))

def incoming (U V : Type) (n : ℕ) :
    Path U (n+1) × V ≃ U × (Path U n × V) :=
  (Equiv.prodCongr (snoc U n).symm (Equiv.refl V)).trans (Equiv.prodAssoc _ _ _)

def switch (U V W : Type) : U × (V × W) ≃ V × (U × W) where
  toFun e := (e.2.1,e.1,e.2.2)
  invFun e := (e.2.1,e.1,e.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def outgoing (U V : Type) (n : ℕ) :
    Path U (n+1) × V ≃ Path U n × (U × V) :=
  (incoming U V n).trans (switch _ _ _)

end Path

namespace Spool

variable {E R M D N : Type} [Fintype E] [Fintype R] [Fintype M]
  [Fintype D] [Fintype N] [DecidableEq E] [DecidableEq R] [DecidableEq D]
  [DecidableEq M] {n : ℕ}

def extend (A : Matrix (Path R n × M) (Path E n × D) ℂ)
    (B : Matrix (R × N) (E × M) ℂ) :
    Matrix (Path R (n+1) × N) (Path E (n+1) × D) ℂ :=
  Iso.perm ((1 : CMatrix (Path R n)) ⊗ₖ B) (Path.outgoing _ _ _) (Path.switch _ _ _) *
    Iso.perm ((1 : CMatrix E) ⊗ₖ A) (Equiv.refl _) (Path.incoming _ _ _)

omit [Fintype D] in
theorem extend_iso {A : Matrix (Path R n × M) (Path E n × D) ℂ}
    {B : Matrix (R × N) (E × M) ℂ} (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) :
    (extend A B)ᴴ * extend A B = 1 :=
  Iso.chain (Iso.perm_iso (Iso.left _ hB) _ _) (Iso.perm_iso (Iso.left _ hA) _ _)

omit [Fintype D] [Fintype N] [DecidableEq M] [DecidableEq D] in
theorem extend_entry (A : Matrix (Path R n × M) (Path E n × D) ℂ)
    (B : Matrix (R × N) (E × M) ℂ) (r : Path R (n+1)) (y : N)
    (p : Path E (n+1)) (x : D) :
    extend A B (r,y) (p,x) =
      ∑ m : M, B (r (Fin.last n),y) (p (Fin.last n),m) * A (Path.drop r,m) (Path.drop p,x) := by
  rw [extend,Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,Iso.perm,Matrix.of_apply,Matrix.kroneckerMap_apply]
  change (∑ e : E, ∑ t : Path R n, ∑ m : M,
    ((1 : CMatrix (Path R n)) (Path.drop r) t * B (r (Fin.last n),y) (e,m)) *
      ((1 : CMatrix E) e (p (Fin.last n)) * A (t,m) (Path.drop p,x))) = _
  simp [Matrix.one_apply,ite_mul,mul_ite,Finset.sum_ite_irrel]

end Spool

end QuantumSwitch.Accuracy.Optimal.Precision
