import QuantumSwitch.Circuits.Composition
import QIT.Channels.Diamond

/-!
# Keeping extra quantum memory across a classically adaptive circuit

The reference may be entangled. The slice proof checks all matrix entries,
including those connecting different basis labels of the extra memory.
-/

open QIT
noncomputable section
namespace QuantumSwitch.Circuit

section Wires
variable {a b c r : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype r] [DecidableEq r]

theorem reindex_entry (e : a ≃ b) (ρ : CMatrix a) (i j : b) :
    (Channel.reindex e).map ρ i j = ρ (e.symm i) (e.symm j) := by
  change MatrixMap.ofReferenceIsometry (ReferenceIsometry.ofEquiv e) ρ i j = _
  rw [MatrixMap.ofReferenceIsometry_apply]
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, ReferenceIsometry.ofEquiv_matrix_apply,
    ← Equiv.symm_apply_eq]

abbrev extend (r : Type) [Fintype r] [DecidableEq r] (L : MatrixMap a b) :
    MatrixMap (a × r) (b × r) := MatrixMap.kron L (Channel.idChannel r).map

def cut (ρ : CMatrix (a × r)) (i j : r) : CMatrix a :=
  Matrix.of fun x y => ρ (x,i) (y,j)

theorem extend_apply (L : MatrixMap a b) (ρ : CMatrix (a × r)) (x y : b × r) :
    extend r L ρ x y = L (cut ρ x.2 y.2) x.1 y.1 :=
  MatrixMap.kron_idChannel_apply_slice L ρ x y

theorem extend_comp (r : Type) [Fintype r] [DecidableEq r]
    (L : MatrixMap b c) (K : MatrixMap a b) :
    extend r (L.comp K) = (extend r L).comp (extend r K) := by
  apply LinearMap.ext
  intro ρ
  simp only [extend, LinearMap.comp_apply, MatrixMap.kron_comp_apply, left_id]

theorem extend_sum {I : Type} [Fintype I] (r : Type) [Fintype r] [DecidableEq r]
    (L : I → MatrixMap a b) : extend r (∑ i, L i) = ∑ i, extend r (L i) := by
  apply LinearMap.ext
  intro ρ
  ext x y
  simp only [LinearMap.sum_apply, Matrix.sum_apply, extend_apply]

theorem extend_twice (r c : Type) [Fintype c] [DecidableEq c] [Fintype r] [DecidableEq r]
    (L : MatrixMap a b) :
    extend r (extend c L) =
      (Channel.reindex (Equiv.prodAssoc b c r).symm).map.comp
        ((extend (c × r) L).comp (Channel.reindex (Equiv.prodAssoc a c r)).map) := by
  apply LinearMap.ext
  intro ρ
  ext x y
  simp only [LinearMap.comp_apply, reindex_entry, extend_apply]
  have h : cut (cut ρ x.2 y.2) x.1.2 y.1.2 =
      cut ((Channel.reindex (Equiv.prodAssoc a c r)).map ρ)
        (x.1.2,x.2) (y.1.2,y.2) := by
    ext u v
    simp only [cut, Matrix.of_apply, reindex_entry]
    rfl
  rw [h]
  rfl

theorem extend_trace (L : MatrixMap a b) (ρ : CMatrix (a × r)) :
    (extend r L ρ).trace = ∑ i : r, (L (cut ρ i i)).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, extend_apply]
  exact Finset.sum_comm
end Wires

variable {S : Type} [DecidableEq S] {p : S → Ports}
variable {X Y R : Register} {Ω : Finset S}

def extendInstrument {ι : Type} [Fintype ι] {Z : ι → Register}
    (M : Instrument X Z) (R : Register) :
    Instrument (X.tensor R) (fun i => (Z i).tensor R) where
  op := fun i => extend R (M.op i)
  cp := fun i => MatrixMap.isCompletelyPositive_kron _ _ (M.cp i) (Channel.idChannel R).completelyPositive
  total := by
    intro ρ
    simp only [extend_trace]
    rw [Finset.sum_comm]
    simp_rw [M.total]
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, cut, Matrix.of_apply]
    exact Finset.sum_comm

/-- Carry R across a whole tree, alongside each node's own memory. -/
def withMemory {X Y : Register} {Ω : Finset S} (c : Circuit p X Y Ω) (R : Register) :
    Circuit p (X.tensor R) (Y.tensor R) Ω :=
  match c with
  | finish D => finish (D.prod (Channel.idChannel R))
  | query s h K next =>
    (query s h (K.tensor R)
      ((next.withMemory R).pre (X := (p s).output.tensor (K.tensor R))
        (Channel.reindex (Equiv.prodAssoc (p s).output K R).symm))).pre
          (X := ((p s).input.tensor K).tensor R) (Channel.reindex (Equiv.prodAssoc (p s).input K R))
  | branch M next => branch (extendInstrument M R) (fun i => (next i).withMemory R)

@[simp] theorem run_withMemory (c : Circuit p X Y Ω) (A : Filling p) (R : Register) :
    (c.withMemory R).run A = extend R (c.run A) := by
  induction c with
  | finish D => rfl
  | query s h K next ih =>
    rw [withMemory, run_pre, run, run_pre, ih, run, extend_comp, extend_twice]
    rfl
  | branch M next ih =>
    rw [withMemory, run, run, extend_sum]
    exact Finset.sum_congr rfl (fun i _ => by rw [ih, extend_comp]; rfl)

end QuantumSwitch.Circuit
