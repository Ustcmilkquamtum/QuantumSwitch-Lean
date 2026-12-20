import QuantumSwitch.Stinespring.Port.Error
import QuantumSwitch.Stinespring.Yoshida.Processing

/-!
# One live input and the receiver ports in a common parallel block

The initial data wire is the first factor of the batch. The n receivers
form its tail, with the untouched senders in memory. At a fixed dilation
the first output and the retained program factor, including in the
presence of an arbitrary reference on the data.
-/

namespace QuantumSwitch.Port

open QIT Matrix Wires

noncomputable section

variable {n : ℕ} {T Z E R : Type} [Fintype T] [DecidableEq T]
  [Fintype Z] [DecidableEq Z] [Fintype E] [DecidableEq E] [Fintype R] [DecidableEq R]

def bundle (T Z : Type) (n : ℕ) :
    (Z × Memory T Z n) ≃ (Words (n+1) Z × Words n T) where
  toFun p := (Fin.cons p.1 p.2.1,p.2.2)
  invFun p := (p.1 0,Fin.tail p.1,p.2)
  left_inv := by rintro ⟨x,r,p⟩; simp
  right_inv := by rintro ⟨x,p⟩; simp

theorem bundle_parallel (A : Channel T Z) (n : ℕ) :
    (Channel.reindex (bundle T Z n).symm).comp
      (((Words.parallel A (n+1)).prod (Channel.idChannel (Words n T))).comp
        (Channel.reindex (bundle T T n))) =
      A.prod (onReceivers A n) := by
  apply Words.channel_eq_on_units
  rintro ⟨x,u,p⟩ ⟨y,v,q⟩
  rw [Wires.comp_map, Wires.comp_map, reindex_map, reindex_map, Matrix.submatrix_single_equiv]
  conv_rhs =>
    rw [single_prod_eq_kronecker_single, prod_map, onReceivers,
      single_prod_eq_kronecker_single, prod_id_map]
  change (((Words.parallel A (n+1)).prod (Channel.idChannel (Words n T))).map
    (Matrix.single (Fin.cons x u,p) (Fin.cons y v,q) 1)).submatrix
      (bundle T Z n) (bundle T Z n) = _
  rw [single_prod_eq_kronecker_single, prod_id_map]
  ext ⟨a,w,b⟩ ⟨a',w',b'⟩
  change (Words.parallel A (n+1)).map
      (Matrix.single (Fin.cons x u) (Fin.cons y v) 1) (Fin.cons a w) (Fin.cons a' w') *
      Matrix.single p q (1 : ℂ) b b' =
    A.map (Matrix.single x y 1) a a' *
      ((Words.parallel A n).map (Matrix.single u v 1) w w' * Matrix.single p q (1 : ℂ) b b')
  rw [Words.parallel_entry, Words.parallel_entry, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, mul_assoc]

theorem product_parallel (V : ReferenceIsometry T (T × E)) (n : ℕ) :
    Yoshida.product V n = Words.parallel (Channel.ofReferenceIsometry V) n := by
  apply channel_eq_of_map_eq
  rw [Words.parallel_kraus (K := fun _ : Unit => V.matrix) _ rfl]
  apply LinearMap.ext
  intro X
  rw [Yoshida.product_map]
  change _ = ∑ _ : Words n Unit,
    Words.tensor (fun _ : Fin n => V.matrix) * X * (Words.tensor (fun _ : Fin n => V.matrix))ᴴ
  rw [Fintype.sum_unique]

def withInput (χ : State (Memory T T n)) :
    Channel T (Words (n+1) T × Words n T) :=
  (Channel.reindex (bundle T T n)).comp (Program.append T χ)

def unbundle (T Z : Type) [Fintype T] [DecidableEq T] [Fintype Z] [DecidableEq Z] (n : ℕ) :
    Channel (Words (n+1) Z × Words n T) (Z × Memory T Z n) :=
  Channel.reindex (bundle T Z n).symm

def first (χ : State (Memory T T n)) (D : Channel (Words (n+1) T) (Words (n+1) (T × E))) :
    Channel T ((T × E) × Memory T (T × E) n) :=
  Yoshida.process (withInput χ) (unbundle T (T × E) n) D

theorem first_map (χ : State (Memory T T n)) (V : ReferenceIsometry T (T × E)) (X : CMatrix T) :
    (first χ (Yoshida.product V (n+1))).map X =
      Matrix.kronecker ((Channel.ofReferenceIsometry V).map X)
        ((onReceivers (Channel.ofReferenceIsometry V) n).map χ.matrix) := by
  rw [product_parallel]
  change ((Channel.reindex (bundle T (T × E) n).symm).comp
    (((Words.parallel (Channel.ofReferenceIsometry V) (n+1)).prod
      (Channel.idChannel (Words n T))).comp (Channel.reindex (bundle T T n)))).map
      ((Program.append T χ).map X) = _
  rw [bundle_parallel, Program.append_map, prod_map]

theorem first_mem (χ : State (Memory T T n)) (V : ReferenceIsometry T (T × E))
    (X : CMatrix (T × R)) :
    ((first χ (Yoshida.product V (n+1))).prod (Channel.idChannel R)).map X =
      Program.carry (((Channel.ofReferenceIsometry V).prod (Channel.idChannel R)).map X)
        ((onReceivers (Channel.ofReferenceIsometry V) n).applyState χ) := by
  ext ⟨⟨z,i⟩,r⟩ ⟨⟨w,j⟩,s⟩
  rw [prod_id_entry, Program.carry_entry, prod_id_entry, first_map]
  rfl

end

end QuantumSwitch.Port
