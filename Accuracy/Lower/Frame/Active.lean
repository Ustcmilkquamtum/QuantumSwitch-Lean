import Accuracy.Lower.Frame.Realize
import Accuracy.Lower.Frame.KernelProjection
import Accuracy.Lower.Frame.Law

/-!
# Active rows of the reshuffled metric

The same array has two indexings: h² by k² and hk by hk. Padding
the first by zero rows pads the second by zero rows and columns.
The embedding is an isometry in both versions.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT
open scoped ComplexConjugate Matrix.Norms.L2Operator

section Embedding

variable {U V W : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

def inject (e : U ↪ V) : Matrix V U ℂ :=
  Matrix.of fun v u => if e u = v then 1 else 0

omit [Fintype U] in
theorem inject_isometry (e : U ↪ V) : (inject e)ᴴ * inject e = 1 := by
  ext i j
  simp [Matrix.mul_apply, inject, Matrix.one_apply, eq_comm]

theorem inject_bound (e : U ↪ V) : Bound 1 (inject e) := by
  intro v
  have he := gram_energy (inject e) v
  rw [inject_isometry,Matrix.one_mulVec,overlap_self] at he
  rw [one_mul]
  exact (Complex.ofReal_injective he).ge

omit [Fintype V] in
theorem inject_row (e : U ↪ V) (X : Matrix U W ℂ) (u : U) (j : W) :
    (inject e * X) (e u) j = X u j := by
  simp [inject,Matrix.mul_apply, ite_mul]

omit [Fintype V] in
theorem inject_col (e : U ↪ V) (X : Matrix W U ℂ) (i : W) (u : U) :
    (X * (inject e)ᴴ) i (e u) = X i u := by
  simp [inject,Matrix.mul_apply, mul_ite]

end Embedding

abbrev Rect (h k : ℕ) := Fin h × Fin k
abbrev Active (h k : ℕ) := Pair h × Pair k
abbrev BlockArray (h k : ℕ) := Matrix (Pair h) (Pair k) ℂ

variable {h k : ℕ}

def pairs (hk : h ≤ k) : Pair h ↪ Pair k where
  toFun p := (Fin.castLE hk p.1,Fin.castLE hk p.2)
  inj' := by
    rintro ⟨a,b⟩ ⟨c,d⟩ he
    simp at he
    exact Prod.ext he.1 he.2

def rows (hk : h ≤ k) : Rect h k ↪ Pair k where
  toFun p := (Fin.castLE hk p.1,p.2)
  inj' := by
    rintro ⟨a,b⟩ ⟨c,d⟩ he
    simp at he
    exact Prod.ext he.1 he.2

def activeMask (hk : h ≤ k) := Finset.univ.map (pairs hk)

theorem symmetric_active (hk : h ≤ k) : SymmetricMask (activeMask hk) := by
  intro p
  simp only [activeMask, Finset.mem_map,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.swap,rfl⟩
  · rintro ⟨x,hx⟩
    exact ⟨x.swap, congrArg Prod.swap hx⟩

@[simp] theorem active_card (hk : h ≤ k) : (activeMask hk).card = h^2 := by
  simp [activeMask,Pair,sq]

def pad (hk : h ≤ k) (X : BlockArray h k) : CMatrix (Pair k) := inject (pairs hk) * X

def realign (X : BlockArray h k) : CMatrix (Rect h k) :=
  Matrix.of fun u v => X (u.1,v.1) (u.2,v.2)

theorem pad_row (hk : h ≤ k) (X : BlockArray h k) (p : Pair h) (j : Pair k) :
    pad hk X (pairs hk p) j = X p j := inject_row _ _ _ _

theorem realign_pad (hk : h ≤ k) (X : BlockArray h k) :
    reshuffle (pad hk X) = inject (rows hk) * realign X * (inject (rows hk))ᴴ := by
  ext ⟨x,i⟩ ⟨y,j⟩
  have hp (a b : Fin h) : pairs hk (a,b) = (Fin.castLE hk a, Fin.castLE hk b) := rfl
  have hr (a : Fin h) (b : Fin k) : rows hk (a,b) = (Fin.castLE hk a,b) := rfl
  simp [reshuffle,pad,inject,hp,hr,realign,Matrix.mul_apply,Fintype.sum_prod_type,
    ite_and,ite_mul,mul_ite,apply_ite (starRingEnd ℂ),Finset.sum_ite_irrel]
  have he (p : Prop) [Decidable p] (f : Fin h → ℂ) :
      (if p then ∑ i, f i else 0) = ∑ i, if p then f i else 0 := by
    by_cases h : p <;> simp [h]
  simp only [he]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  split_ifs <;> rfl

theorem pad_physical (hk : h ≤ k) {X : BlockArray h k} (hX : ‖realign X‖ ≤ 1/2) :
    ∃ G : Geometry k, G.Z = pad hk X := by
  apply realise
  rw [realign_pad]
  have ha := inject_bound (rows hk)
  have hb : Bound ((1/2:ℝ)^2) (realign X) := (Bound.of_norm _).mono
    (pow_le_pow_left₀ (norm_nonneg _) hX _)
  have he := (ha.adjoint (by norm_num)).comp (hb.comp ha (by norm_num)) (by positivity)
  rwa [one_mul,mul_one] at he

theorem pad_horizontal (hk : h ≤ k) {X : BlockArray h k} (hX : FullRows X) :
    pad hk X * nullProjector X = 0 := by
  rw [pad,Matrix.mul_assoc,hX.horizontal,Matrix.mul_zero]

theorem active_trace (hk : h ≤ k) {X : BlockArray h k} (hX : FullRows X) :
    (nullProjector X).trace = (k : ℂ)^2 - (activeMask hk).card := by
  rw [hX.trace]
  simp [Pair,sq]

def padScore (hk : h ≤ k) (S : Matrix (Pair k) (Pair h) ℂ) : CMatrix (Pair k) :=
  S * (inject (pairs hk))ᴴ

theorem score_active (hk : h ≤ k) (S : Matrix (Pair k) (Pair h) ℂ) (i : Pair k) (p : Pair h) :
    padScore hk S i (pairs hk p) = S i p := inject_col _ _ _ _

theorem score_product (hk : h ≤ k) (S T : Matrix (Pair k) (Pair h) ℂ) :
    scorePair (activeMask hk) (padScore hk S) (padScore hk T) = S * Tᵀ := by
  ext i j
  rw [scorePair,Matrix.of_apply,activeMask,Finset.sum_map]
  simp only [score_active,Matrix.mul_apply,Matrix.transpose_apply]

end QuantumSwitch.Accuracy.Lower.Frame
