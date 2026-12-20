import QuantumSwitch.Stinespring.Yoshida.Routing
import QuantumSwitch.Stinespring.Yoshida.Twirl
import QuantumSwitch.Stinespring.Haar

/-!
# Recovery of the joint output on the systems and all environments

The record decoder is applied to the permutation register only.
Each matrix block indexed by the visible outputs undergoes the same
environment twirl. Thus the joint output uses one shared unitary in
every slot, even on inputs entangled across the slots.
-/

namespace QuantumSwitch.Yoshida

open QIT Matrix Wires MeasureTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

theorem entry_integral {Ω X : Type} [MeasurableSpace Ω] [Fintype X] [DecidableEq X]
    {ν : Measure Ω} {f : Ω → CMatrix X} (hf : Integrable f ν) (i j : X) :
    (∫ t, f t ∂ν) i j = ∫ t, f t i j ∂ν := by
  let L : CMatrix X →ₗ[ℂ] ℂ :=
    { toFun := fun M => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact (L.toContinuousLinearMap.integral_comp_comm hf).symm

variable {T E : Type} [Fintype T] [DecidableEq T] [Fintype E] [DecidableEq E]
  {A : Channel T T}

/-- Product isometry with the environment words preceding the system words. -/
def groupedMatrix (v : Dilation A E) (n : ℕ) :
    Matrix (Words n E × Words n T) (Words n T) ℂ := expanded (slice v.iso.matrix) n

theorem grouped_entry (v : Dilation A E) (n : ℕ) (e : Words n E) (y x : Words n T) :
    groupedMatrix v n (e,y) x = ∏ j, v.iso.matrix (y j,e j) (x j) := rfl

theorem rotate_entry (v : Dilation A E) (U : Matrix.unitaryGroup E ℂ) (y x : T) (i : E) :
    (v.rotate U).iso.matrix (y,i) x = ∑ k, U.val i k * v.iso.matrix (y,k) x := by
  change Dilation.frame (v.rotate U).iso (x,y) i = _
  rw [Dilation.frame_rotate, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- The same U acts on every physical environment. -/
theorem grouped_rotate (v : Dilation A E) (n : ℕ) (U : Matrix.unitaryGroup E ℂ) :
    groupedMatrix (v.rotate U) n =
      keep (Words n T) (parallelUnitary n U).val * groupedMatrix v n := by
  ext ⟨e,y⟩ x
  rw [grouped_entry, keep_mul_apply]
  simp_rw [rotate_entry]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.prod_mul_distrib]
  rfl

def groupedOutput (v : Dilation A E) (n : ℕ) (X : CMatrix (Words n T)) :
    CMatrix (Words n E × Words n T) :=
  groupedMatrix v n * X * (groupedMatrix v n)ᴴ

theorem grouped_block (v : Dilation A E) (n : ℕ) (X : CMatrix (Words n T))
    (U : Matrix.unitaryGroup E ℂ) (x y : Words n T) :
    block (groupedOutput (v.rotate U) n X) x y =
      orbit (block (groupedOutput v n X) x y) U := by
  have h : groupedOutput (v.rotate U) n X =
      keep (Words n T) (parallelUnitary n U).val * groupedOutput v n X *
        (keep (Words n T) (parallelUnitary n U).val)ᴴ := by
    simp only [groupedOutput, grouped_rotate, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [h]
  ext i j
  exact keep_sandwich_apply _ _ i j x y

theorem grouped_continuous (n : ℕ) (X : CMatrix (Words n T)) :
    Continuous (fun v : Dilation A E => groupedOutput v n X) := by
  have h : Continuous (fun v : Dilation A E => groupedMatrix v n) := by
    apply continuous_matrix
    rintro ⟨e,y⟩ x
    simp_rw [grouped_entry]
    apply continuous_finsetProd
    exact fun i _ => Dilation.continuous_matrix.matrix_elem _ _
  exact (h.matrix_mul continuous_const).matrix_mul h.matrix_conjTranspose

variable [Nonempty E]

theorem grouped_integrable (v : Dilation A E) (n : ℕ) (X : CMatrix (Words n T)) :
    Integrable (fun U => groupedOutput (v.rotate U) n X) unitaryHaarMeasure :=
  ((grouped_continuous n X).comp v.rotate_continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Known decoder, with a fixed maximally mixed fallback. -/
def recover (E : Type) [Fintype E] [DecidableEq E] [Nonempty E] (n : ℕ) :
    Channel (Perm n) (Words n E) :=
  decoder (permutations E n) (Words.productState (State.maximallyMixed E) n)

/-- The physical procedure ending in environment-first order. -/
def grouped (E : Type) [Fintype E] [DecidableEq E] [Nonempty E] (A : Channel T T)
    (n : ℕ) : Channel (Words n T) (Words n E × Words n T) :=
  ((recover E n).prod (Channel.idChannel (Words n T))).comp (labeled A n)

theorem grouped_map (v : Dilation A E) (n : ℕ) (X : CMatrix (Words n T)) :
    (grouped E A n).map X =
      ∫ U, groupedOutput (v.rotate U) n X ∂unitaryHaarMeasure := by
  have hK : A.map = MatrixMap.ofKraus (slice v.iso.matrix) :=
    (congrArg Channel.map v.realizes.symm).trans (outputChannel_slices v.iso)
  rw [grouped, Wires.comp_map, labeled_eq_record A _ hK]
  ext ⟨i,x⟩ ⟨j,y⟩
  rw [prod_id_entry]
  have hblock (Y : CMatrix (Words n E × Words n T)) :
      block (((record (permutations E n)).prod (Channel.idChannel (Words n T))).map Y) x y =
        (record (permutations E n)).map (block Y x y) := by
    ext g h
    exact prod_id_entry _ _ _ _ _ _
  rw [hblock, recover, decoder_twirl, entry_integral (orbit_integrable _),
    entry_integral (grouped_integrable v n X)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun U => ?_
  exact congrFun (congrFun (grouped_block v n X U x y).symm i) j

end

end QuantumSwitch.Yoshida
