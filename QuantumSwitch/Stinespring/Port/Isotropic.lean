import QuantumSwitch.Stinespring.Port.PartialTranspose
import QuantumSwitch.Stinespring.Port.Reduction
import QuantumSwitch.Stinespring.Yoshida.Schur

/-!
# The two-dimensional isotropic commutant

After partial transpose, Schur–Weyl duality with n = 2 leaves only the
identity and the transposition. Undoing the partial transpose gives the
identity and the unnormalized maximally entangled projector.
-/

namespace QuantumSwitch.Port

open QIT Matrix Wires
open scoped Kronecker

noncomputable section

variable {T : Type} [Fintype T] [DecidableEq T]

def pairIndex (T : Type) : (T × T) ≃ Words 2 T where
  toFun p := ![p.1,p.2]
  invFun f := (f 0,f 1)
  left_inv _ := rfl
  right_inv := by
    intro f
    funext i
    fin_cases i <;> rfl

def flipOp (T : Type) [DecidableEq T] : CMatrix (T × T) :=
  Matrix.of fun p q => if p = q.swap then 1 else 0

def identityChoi (T : Type) [DecidableEq T] : CMatrix (T × T) :=
  Matrix.of fun p q => if p.1 = p.2 ∧ q.1 = q.2 then 1 else 0

theorem id_choi : MatrixMap.choi (Channel.idChannel T).map = identityChoi T := by
  rw [idChannel_map]
  ext ⟨x,a⟩ ⟨y,b⟩
  change Matrix.single x y (1 : ℂ) a b = _
  rw [Matrix.single_apply]
  rfl

private theorem perm_two (g : Yoshida.Perm 2) : g = 1 ∨ g = Equiv.swap 0 1 := by
  have hn : g 0 ≠ g 1 := g.injective.ne (by decide)
  have hz (i : Fin 2) : i = 0 ∨ i = 1 := by omega
  rcases hz (g 0) with h0|h0 <;>
    rcases hz (g 1) with h1|h1
  · exact (hn (h0.trans h1.symm)).elim
  · left
    apply Equiv.ext
    intro i
    fin_cases i
    · exact h0
    · exact h1
  · right
    apply Equiv.ext
    intro i
    fin_cases i
    · simpa using h0
    · simpa using h1
  · exact (hn (h0.trans h1.symm)).elim

private def two := Matrix.reindexAlgEquiv ℂ ℂ (pairIndex T)

private theorem two_action (U : Rotation T) :
    two (U.val ⊗ₖ U.val) = (Yoshida.parallelUnitary 2 U).val := by
  ext x y
  change U.val (x 0) (y 0) * U.val (x 1) (y 1) = ∏ i, U.val (x i) (y i)
  rw [Fin.prod_univ_two]

private theorem two_flip :
    (two (T := T)).symm (Yoshida.op (Yoshida.permutations T 2) (Equiv.swap 0 1)) = flipOp T := by
  ext p q
  change Yoshida.op (Yoshida.permutations T 2) (Equiv.swap 0 1) (pairIndex T p) (pairIndex T q) = _
  rw [Yoshida.perm_entry]
  have he : pairIndex T q ∘ (Equiv.swap (0 : Fin 2) 1).symm = pairIndex T q.swap := by
    funext i
    fin_cases i <;> simp <;> rfl
  simp only [he, Equiv.apply_eq_iff_eq, flipOp, Matrix.of_apply]

private theorem two_span {Y : CMatrix (Words 2 T)}
    (h : Y ∈ Yoshida.algebra (Yoshida.permutations T 2)) :
    ∃ a b : ℂ, (two (T := T)).symm Y = a • (1 : CMatrix (T × T)) + b • flipOp T := by
  induction h using Submodule.span_induction with
  | mem Y h =>
    obtain ⟨g,rfl⟩ := h
    rcases perm_two g with rfl | rfl
    · exact ⟨1,0,by simp⟩
    · exact ⟨0,1,by simp [two_flip]⟩
  | zero => exact ⟨0,0,by simp⟩
  | add X Y _ _ hX hY =>
    obtain ⟨a,b,hx⟩ := hX
    obtain ⟨c,d,hy⟩ := hY
    exact ⟨a+c,b+d,by rw [map_add, hx, hy, add_smul, add_smul]; abel⟩
  | smul z X _ hX =>
    obtain ⟨a,b,hx⟩ := hX
    exact ⟨z*a,z*b,by rw [map_smul, hx, smul_add, smul_smul, smul_smul]⟩

theorem isotropic (D : CMatrix (T × T)) (h : ∀ U : Rotation T, Commute D (pairAction U)) :
    ∃ a b : ℂ, Dᵀ = a • (1 : CMatrix (T × T)) + b • identityChoi T := by
  have hs : two (pt D) ∈ Yoshida.algebra (Yoshida.permutations T 2) := by
    apply Yoshida.schur
    intro U
    rw [← two_action]
    exact (pt_commute D U (h U)).map two
  obtain ⟨a,b,he⟩ := two_span hs
  rw [AlgEquiv.symm_apply_apply] at he
  refine ⟨a,b,?_⟩
  rw [← pt_involution D, he]
  ext ⟨x,u⟩ ⟨y,v⟩
  simp [pt, flipOp, identityChoi, Matrix.one_apply, and_comm, eq_comm]

theorem choi_isotropic {n : ℕ} (c : YoungDiagram → ℝ) (hn : 0 < n)
    (hc : ((central T n c)ᴴ * central T n c).trace = 1) :
    ∃ a b : ℂ, MatrixMap.choi
      (Program.decode (retrieve (measurement T n hn) T) (resource _ hc).state).map =
      a • (1 : CMatrix (T × T)) + b • identityChoi T := by
  rw [choi_decode]
  exact isotropic _ (fun U => reduced_sum_commutes U n c)

end

end QuantumSwitch.Port
