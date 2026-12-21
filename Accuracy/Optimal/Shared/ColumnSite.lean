import Accuracy.Optimal.Shared.RetireRows
import Accuracy.Optimal.Moments.GeneratorBlock
import Accuracy.Optimal.Moments.ColumnCut

/-! # Changing a single X site and its spectator -/

open Equiv Matrix QIT
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.ColumnSite
open Young Lower Moments

variable {T D : Type} [Fintype T] [DecidableEq T] [Fintype D] [DecidableEq D] {n : ℕ}

omit [Fintype T] in
theorem singleton (s : Fin n) (A : CMatrix T) : atSite s A = masked {s} A := by
  simp only [atSite,masked,Finset.mem_singleton]

omit [Fintype T] in
theorem site_adjoint (s : Fin n) (A : CMatrix T) : (atSite s A)ᴴ = atSite s Aᴴ := by
  rw [singleton,masked_adjoint,← singleton]

omit [Fintype T] in
theorem site_one (s : Fin n) : atSite s (1 : CMatrix T) = 1 := by
  rw [singleton,masked_one]

omit [Fintype T] in
theorem site_zero (s : Fin n) : atSite s (0 : CMatrix T) = 0 := by
  ext
  simp only [atSite_entry,Matrix.zero_apply,zero_mul]

theorem site_psd (s : Fin n) {A : CMatrix T} (ha : 0 ≤ A) : 0 ≤ atSite s A := by
  rw [singleton]
  exact masked_pos _ ha

theorem site_mono (s : Fin n) {A B : CMatrix T} (h : A ≤ B) : atSite s A ≤ atSite s B := by
  have he : atSite s (B-A) = atSite s B - atSite s A := by
    ext
    simp only [atSite_entry,Matrix.sub_apply,sub_mul]
  rw [← sub_nonneg,← he]
  exact site_psd _ (sub_nonneg.mpr h)

omit [Fintype T] in
theorem site_smul (s : Fin n) (a : ℝ) (A : CMatrix T) :
    atSite s (a • A) = a • atSite s A := by
  ext
  simp only [atSite_entry,Matrix.smul_apply,smul_mul_assoc]

theorem outside_commute {s : Fin n} {b : Finset (Fin n)} (h : s ∉ b) (A : CMatrix T) :
    Commute (subsetSym (wires T n) b) (atSite s A) := by
  rw [singleton]
  apply masked_sym_commute
  intro g i
  simp only [Finset.mem_singleton]
  have he : Perm.ofSubtype g s = s := Perm.ofSubtype_apply_of_not_mem _ h
  exact ⟨fun hi => by rw [hi,he],fun hi => (Perm.ofSubtype g).injective (hi.trans he.symm)⟩

theorem one_more (h : ℕ) (s : Fin n) (A : CMatrix T) :
    rowCut T n (h+1) * atSite s A * rowCut T n h = atSite s A * rowCut T n h := by
  rw [Matrix.mul_assoc]
  apply mulVec_injective
  funext x
  rw [← mulVec_mulVec]
  apply BeforeCut.rows (a := s)
  intro t ht hn
  have hz := subsetSym_cut_zero (T := T) t ht (Nat.succ_pos h)
  rw [Nat.add_sub_cancel] at hz
  rw [mulVec_mulVec,← Matrix.mul_assoc,(outside_commute hn A).eq,
    Matrix.mul_assoc,hz,Matrix.mul_zero,zero_mulVec]

abbrev Sectors (n : ℕ) (T D : Type) := Words n T × Words n D

def cap (T D : Type) [DecidableEq T] [Fintype T] [DecidableEq D] (n h : ℕ) :
    CMatrix (Sectors n T D) := rowCut T n h ⊗ₖ (1 : CMatrix (Words n D))

def oneSite (s : Fin n) (A : CMatrix T) (B : CMatrix D) : CMatrix (Sectors n T D) :=
  atSite s A ⊗ₖ atSite s B

theorem oneSite_mul (s : Fin n) (A C : CMatrix T) (B E : CMatrix D) :
    oneSite s A B * oneSite s C E = oneSite s (A*C) (B*E) := by
  rw [oneSite,oneSite,← Matrix.mul_kronecker_mul,site_mul,site_mul,oneSite]

omit [Fintype T] [Fintype D] in
theorem oneSite_adjoint (s : Fin n) (A : CMatrix T) (B : CMatrix D) :
    (oneSite s A B)ᴴ = oneSite s Aᴴ Bᴴ := by
  rw [oneSite,oneSite,conjTranspose_kronecker,site_adjoint,site_adjoint]

theorem oneSite_commute {s t : Fin n} (h : s ≠ t) (A C : CMatrix T) (B E : CMatrix D) :
    Commute (oneSite s A B) (oneSite t C E) := by
  unfold Commute SemiconjBy oneSite
  rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,(site_commute n h A C).eq,
    (site_commute n h B E).eq]

theorem oneSite_cap (h : ℕ) (s : Fin n) (A : CMatrix T) (B : CMatrix D) :
    cap T D n (h+1) * oneSite s A B * cap T D n h = oneSite s A B * cap T D n h := by
  unfold cap oneSite
  rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
    one_more,Matrix.one_mul]

theorem cap_square (T D : Type) [Fintype T] [DecidableEq T] [Fintype D] [DecidableEq D]
    (n h : ℕ) : cap T D n h * cap T D n h = cap T D n h := by
  rw [cap,← Matrix.mul_kronecker_mul,rowCut_square,Matrix.one_mul]

theorem cap_adjoint (T D : Type) [Fintype T] [DecidableEq T] [DecidableEq D]
    (n h : ℕ) : (cap T D n h)ᴴ = cap T D n h := by
  rw [cap,conjTranspose_kronecker,rowCut_adjoint,conjTranspose_one]

end QuantumSwitch.Accuracy.Optimal.Shared.ColumnSite
