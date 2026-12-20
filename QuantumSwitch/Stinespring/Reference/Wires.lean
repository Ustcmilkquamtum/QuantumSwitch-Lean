import QuantumSwitch.Circuits.Provider
import QIT.States.TraceNorm.Variational

/-!
# Passing an untouched reference through the user's memory

All identities hold on arbitrary matrices, including the off-diagonal
slices of the reference. The right-associated coordinates are those of
an enlarged user memory.
-/

open QIT Matrix
noncomputable section
namespace QuantumSwitch.JointReference

open Circuit

variable {X Y Z R P Q : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z] [Fintype R] [DecidableEq R] [Fintype P] [DecidableEq P]
  [Fintype Q] [DecidableEq Q]
  (S : Type) [Fintype S] [DecidableEq S]

/-- A channel on the original wires tensored with the spectator, then
regrouped to make the spectator a component of the user's memory. -/
def enlarge (M : Channel (X × R) (Y × P)) : Channel (X × R × S) (Y × P × S) :=
  (Channel.reindex (Equiv.prodAssoc Y P S)).comp
    ((M.prod (Channel.idChannel S)).comp (Channel.reindex (Equiv.prodAssoc X R S).symm))

def augment (L : MatrixMap (X × R) (Y × P)) : MatrixMap (X × R × S) (Y × P × S) :=
  (Channel.reindex (Equiv.prodAssoc Y P S)).map.comp
    ((extend S L).comp (Channel.reindex (Equiv.prodAssoc X R S).symm).map)

theorem enlarge_map (M : Channel (X × R) (Y × P)) :
    (enlarge S M).map = augment S M.map := rfl

def part (ρ : CMatrix (X × R × S)) (i j : S) : CMatrix (X × R) :=
  Matrix.of fun a b => ρ (a.1,a.2,i) (b.1,b.2,j)

theorem augment_apply (L : MatrixMap (X × R) (Y × P)) (ρ : CMatrix (X × R × S))
    (a b : Y × P × S) :
    augment S L ρ a b = L (part S ρ a.2.2 b.2.2) (a.1,a.2.1) (b.1,b.2.1) := by
  rw [augment,LinearMap.comp_apply,reindex_entry,LinearMap.comp_apply,extend_apply]
  have h (i j : S) :
      cut ((Channel.reindex (Equiv.prodAssoc X R S).symm).map ρ) i j = part S ρ i j := by
    ext x y
    rw [cut,Matrix.of_apply,reindex_entry]
    rfl
  rw [h]
  rfl

theorem part_augment (L : MatrixMap (X × R) (Y × P)) (ρ : CMatrix (X × R × S)) (i j : S) :
    part S (augment S L ρ) i j = L (part S ρ i j) := by
  ext x y
  exact augment_apply S L ρ (x.1,x.2,i) (y.1,y.2,j)

theorem augment_comp (L : MatrixMap (Y × P) (Z × Q)) (K : MatrixMap (X × R) (Y × P)) :
    augment S (L.comp K) = (augment S L).comp (augment S K) := by
  apply LinearMap.ext
  intro ρ
  ext x y
  rw [augment_apply,LinearMap.comp_apply,LinearMap.comp_apply,augment_apply,part_augment]

theorem augment_sum {I : Type} [Fintype I] (L : I → MatrixMap (X × R) (Y × P)) :
    augment S (∑ i, L i) = ∑ i, augment S (L i) := by
  apply LinearMap.ext
  intro ρ
  ext x y
  simp only [augment_apply,LinearMap.sum_apply,Matrix.sum_apply]

theorem augment_memory (R : Type) [Fintype R] [DecidableEq R] (L : MatrixMap X Y) :
    augment S (extend R L) = extend (R × S) L := by
  apply LinearMap.ext
  intro ρ
  ext x y
  rw [augment_apply,extend_apply,extend_apply]
  rfl

/-- An intervention carries a second, inaccessible wire H through the
user's action. It is distinct from the extra user memory S. -/
def intervene (H : Type) [Fintype H] [DecidableEq H] (M : MatrixMap (X × R) (Y × P)) :
    MatrixMap ((X × H) × R) ((Y × H) × P) :=
  (Channel.reindex (Program.exchangeRight Y P H)).map.comp
    ((extend H M).comp (Channel.reindex (Program.exchangeRight X H R)).map)

theorem intervene_apply (H : Type) [Fintype H] [DecidableEq H] (M : MatrixMap (X × R) (Y × P))
    (ρ : CMatrix ((X × H) × R)) (a b : (Y × H) × P) :
    intervene H M ρ a b =
      M (Matrix.of fun u v => ρ ((u.1,a.1.2),u.2) ((v.1,b.1.2),v.2))
        (a.1.1,a.2) (b.1.1,b.2) := by
  rw [intervene,LinearMap.comp_apply,reindex_entry,LinearMap.comp_apply,extend_apply]
  have h (i j : H) : cut ((Channel.reindex (Program.exchangeRight X H R)).map ρ) i j =
      Matrix.of fun u v => ρ ((u.1,i),u.2) ((v.1,j),v.2) := by
    ext x y
    rw [cut,Matrix.of_apply,reindex_entry]
    rfl
  rw [h]
  rfl

theorem augment_intervene (H : Type) [Fintype H] [DecidableEq H] (M : MatrixMap (X × R) (Y × P)) :
    augment S (intervene H M) = intervene H (augment S M) := by
  apply LinearMap.ext
  intro ρ
  ext x y
  rw [augment_apply,intervene_apply,intervene_apply,augment_apply]
  rfl

theorem regroup (X R : Type) [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R]
    (ρ : CMatrix ((X × R) × S)) :
    (Channel.reindex (Equiv.prodAssoc X R S).symm).map
      ((Channel.reindex (Equiv.prodAssoc X R S)).map ρ) = ρ := by
  ext i j
  simp only [reindex_entry,Equiv.symm_symm,Equiv.symm_apply_apply]

theorem augment_regroup (L : MatrixMap (X × R) (Y × P)) (ρ : CMatrix ((X × R) × S)) :
    augment S L ((Channel.reindex (Equiv.prodAssoc X R S)).map ρ) =
      (Channel.reindex (Equiv.prodAssoc Y P S)).map (extend S L ρ) := by
  rw [augment,LinearMap.comp_apply,LinearMap.comp_apply,regroup]

theorem reindex_norm (e : X ≃ Y) (ρ : CMatrix X) :
    traceNorm ((Channel.reindex e).map ρ) = traceNorm ρ := by
  have h : (Channel.reindex e).map ρ = ρ.submatrix e.symm e.symm :=
    Matrix.ext fun x y => reindex_entry e ρ x y
  rw [h,traceNorm_submatrix_equiv]

end QuantumSwitch.JointReference
