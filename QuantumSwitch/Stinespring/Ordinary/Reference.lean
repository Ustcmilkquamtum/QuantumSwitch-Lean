import QuantumSwitch.Stinespring.Ordinary.Blocks

/-!
# Ordinary ABA on arbitrary reference inputs and on unitary channels

Keeping any pair of reference indices r,s gives the full matrix identity,
including for entangled inputs. The unitary special case only needs the
repeated input A to be isometric.
-/

namespace QuantumSwitch.OrdinaryABA

open QIT Matrix QuantumSwitch.Wires

noncomputable section

universe u v w z

variable {T : Type u} [Fintype T] [DecidableEq T]
variable (φ : PureVector T) (V : ReferenceIsometry T T)

theorem unitary_factor (b : CMatrix T) (p q : Fin 2 × T) (d : T) :
    kraus φ V.matrix b V.matrix (p,d) q =
      switchOp V.matrix b p q * (pushPure V φ).amp d := by
  obtain ⟨c,x⟩ := p
  obtain ⟨c',y⟩ := q
  by_cases hc : c = 0 <;> simp [kraus_apply, hc, pushPure, ite_mul]

theorem unitary_exact (B : Channel T T) :
    circuit φ (Channel.ofReferenceIsometry V) B =
      qSwitch (Channel.ofReferenceIsometry V) B := by
  let K := fun _ : Unit => V.matrix
  have hA : (Channel.ofReferenceIsometry V).map = MatrixMap.ofKraus K := rfl
  let A := Channel.ofReferenceIsometry V
  have haux (c : Fin 2) :
      extra φ V.matrix V.matrix c = (pushPure V φ).amp := by simp [extra, pushPure]
  have hpath (b : CMatrix T) (c : Fin 2) :
      path V.matrix b V.matrix c = orderedOp V.matrix b c := rfl
  apply channel_eq_of_map_eq
  apply LinearMap.ext
  intro X
  ext ⟨c,x⟩ ⟨c',y⟩
  change controlBlock ((circuit φ A B).map X) c c' x y =
    controlBlock ((qSwitch A B).map X) c c' x y
  rw [circuit_block φ A B hA B.map_eq_ofKraus,
    qSwitch_map_eq_ofKraus A B hA B.map_eq_ofKraus]
  change _ = controlBlock (switchMap K B.kraus X) c c' x y
  rw [switchMap_block]
  have hs := amp_normalized (pushPure V φ)
  simp at hs
  simp [K, haux, hpath, hs]

variable {R : Type z} [Fintype R] [DecidableEq R]

/-- Compute an entire T-by-T block at once, for any pair of reference indices. -/
def refBlock (X : CMatrix ((Fin 2 × T) × R)) (c c' : Fin 2) (r s : R) : CMatrix T :=
  controlBlock (X.submatrix (fun p => (p,r)) (fun q => (q,s))) c c'

theorem refBlock_map (F : Channel (Fin 2 × T) (Fin 2 × T))
    (X : CMatrix ((Fin 2 × T) × R)) (c c' : Fin 2) (r s : R) :
    refBlock ((F.prod (Channel.idChannel R)).map X) c c' r s =
      controlBlock (F.map (X.submatrix (fun p => (p,r)) (fun q => (q,s)))) c c' := by
  ext x y
  exact MatrixMap.kron_idChannel_apply_slice F.map X ((c,x),r) ((c',y),s)

variable {I : Type v} {J : Type w} [Fintype I] [Fintype J]

/-- Eqs. (ordinary) and (ordinaryoff) after discarding D. The first two
equalities also fix both diagonal blocks of the same output. -/
theorem with_reference (A B : Channel T T) {K : I → CMatrix T} {L : J → CMatrix T}
    (hA : A.map = MatrixMap.ofKraus K) (hB : B.map = MatrixMap.ofKraus L)
    (X : CMatrix ((Fin 2 × T) × R)) (r s : R) :
    let Y := ((circuit φ A B).prod (Channel.idChannel R)).map X
    refBlock Y 0 0 r s = B.map (A.map (refBlock X 0 0 r s)) ∧
    refBlock Y 1 1 r s = A.map (B.map (refBlock X 1 1 r s)) ∧
    refBlock Y 0 1 r s =
      ∑ i, ∑ k, (star φ.amp ⬝ᵥ (((K i)ᴴ * K k).mulVec φ.amp)) •
        ∑ j, L j * K i * refBlock X 0 1 r s * (K k * L j)ᴴ := by
  dsimp only
  simp_rw [refBlock_map, ← overlap_eq]
  exact ⟨diagonal_zero φ A B hA hB _, diagonal_one φ A B hA hB _,
    off_diagonal φ A B hA hB _⟩

end

end QuantumSwitch.OrdinaryABA
