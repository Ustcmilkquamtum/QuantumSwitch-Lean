import QuantumSwitch.Stinespring.Yoshida.Grouped

/-!
# Parallel common random dilation, with arbitrary spectator systems

This module proves the ordinary parallel-query conversion used by the
upper bounds, including the full reference extension. A single hidden
dilation occurs throughout the product. All control operations in the
construction are independent of the input channel.

Sources: arXiv:2611.10615v5 S3 and Accuracy Note, the parallel batch.
-/

namespace QuantumSwitch.Yoshida

open QIT Matrix Wires MeasureTheory

open scoped Matrix.Norms.L2Operator

noncomputable section

variable {T E S : Type} [Fintype T] [DecidableEq T]
  [Fintype E] [DecidableEq E] [Fintype S] [DecidableEq S] {A : Channel T T}

def collect (T E : Type) (n : ℕ) :
    (Words n E × Words n T) ≃ Words n (T × E) where
  toFun p i := (p.2 i,p.1 i)
  invFun f := (fun i => (f i).2, fun i => (f i).1)
  left_inv _ := rfl
  right_inv _ := rfl

/-- n parallel uses of a given dilation, before averaging. -/
def product (V : ReferenceIsometry T (T × E)) (n : ℕ) :
    Channel (Words n T) (Words n (T × E)) :=
  Channel.ofReferenceIsometry (Words.tensorIso (fun _ : Fin n => V))

theorem product_map (V : ReferenceIsometry T (T × E)) (n : ℕ) (X : CMatrix (Words n T)) :
    (product V n).map X =
      Words.tensor (fun _ : Fin n => V.matrix) * X * (Words.tensor (fun _ : Fin n => V.matrix))ᴴ :=
  MatrixMap.ofReferenceIsometry_apply _ _

theorem collect_output (v : Dilation A E) (n : ℕ) (X : CMatrix (Words n T)) :
    (Channel.reindex (collect T E n)).map (groupedOutput v n X) =
      (product v.iso n).map X := by
  rw [reindex_map, product_map]
  rfl

theorem product_continuous (n : ℕ) (X : CMatrix (Words n T)) :
    Continuous (fun v : Dilation A E => (product v.iso n).map X) := by
  simp_rw [← collect_output]
  exact (LinearMap.continuous_of_finiteDimensional
    (Channel.reindex (collect T E n)).map).comp (grouped_continuous n X)

theorem product_ref_continuous (n : ℕ) (X : CMatrix (Words n T × S)) :
    Continuous (fun v : Dilation A E => ((product v.iso n).prod (Channel.idChannel S)).map X) := by
  apply continuous_matrix
  rintro ⟨x,i⟩ ⟨y,j⟩
  simp_rw [prod_id_entry]
  exact (product_continuous (A := A) (E := E) n (block X i j)).matrix_elem x y

variable [Nonempty E]

/-- Ordinary implementation of the random dilation block. -/
def batch (E : Type) [Fintype E] [DecidableEq E] [Nonempty E]
    (A : Channel T T) (n : ℕ) : Channel (Words n T) (Words n (T × E)) :=
  (Channel.reindex (collect T E n)).comp (grouped E A n)

theorem batch_map (v : Dilation A E) (n : ℕ) (X : CMatrix (Words n T)) :
    (batch E A n).map X = ∫ U, (product (v.rotate U).iso n).map X ∂unitaryHaarMeasure := by
  rw [batch, Wires.comp_map, grouped_map v]
  have h := (Channel.reindex (collect T E n)).map.toContinuousLinearMap.integral_comp_comm
    (grouped_integrable v n X)
  simp_rw [← collect_output]
  exact h.symm

theorem product_ref_integrable (v : Dilation A E) (n : ℕ) (X : CMatrix (Words n T × S)) :
    Integrable (fun u : Dilation A E => ((product u.iso n).prod (Channel.idChannel S)).map X)
      (DilationLaw.haar v).measure := by
  have h := product_ref_continuous (A := A) (E := E) n X
  exact (integrable_map_measure h.aestronglyMeasurable
    v.rotate_continuous.measurable.aemeasurable).mpr
      ((h.comp v.rotate_continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))

/-- The parallel conversion as an identity of channels on arbitrary
operator inputs with any untouched external register. -/
theorem batch_map_ref (v : Dilation A E) (n : ℕ) (X : CMatrix (Words n T × S)) :
    ((batch E A n).prod (Channel.idChannel S)).map X =
      ∫ u : Dilation A E, ((product u.iso n).prod (Channel.idChannel S)).map X ∂(DilationLaw.haar v).measure := by
  have h := product_ref_continuous (A := A) (E := E) n X
  unfold DilationLaw.haar
  simp only
  rw [integral_map v.rotate_continuous.measurable.aemeasurable h.aestronglyMeasurable]
  have hp (Y : CMatrix (Words n T)) :
      Integrable (fun U => (product (v.rotate U).iso n).map Y) unitaryHaarMeasure :=
    ((product_continuous n Y).comp v.rotate_continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hr : Integrable (fun U => ((product (v.rotate U).iso n).prod (Channel.idChannel S)).map X)
      unitaryHaarMeasure :=
    (h.comp v.rotate_continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  ext ⟨x,i⟩ ⟨y,j⟩
  rw [prod_id_entry, batch_map v, entry_integral (hp _), entry_integral hr]
  simp_rw [prod_id_entry]

end

end QuantumSwitch.Yoshida
