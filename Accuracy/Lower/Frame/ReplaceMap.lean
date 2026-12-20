import Accuracy.Lower.Frame.Rows

/-!
# Linear replacement on the unchanged suffix subspace

The paired-history relation determines the changed vector uniquely.
This follows from the row estimate for a singleton family with an
arbitrary finite operator norm. We use a linear extension for convenient
algebra, and evaluate it only on vectors in the unchanged subspace.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT Function
open scoped Matrix.Norms.L2Operator

variable {T X Y : Register} {n : ℕ} {E R S : Type} [Fintype E] [Fintype R] [Fintype S]
  [DecidableEq R] [DecidableEq S] {C : Comb T X Y n} {b : Base T E n}
  {s t : Fin n} {u v w : Space C E R → ℂ} {F : E → CMatrix T}

omit [Fintype R] in
theorem replacement_exists (hv : v ∈ sector C R (b.before s.val)) (F : E → CMatrix T) :
    ∃ u, (u,v) ∈ replacement C R b s F := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    rcases hv with ⟨A,hA,r,x,rfl⟩
    exact ⟨_, replacement_atom hA r x F⟩
  | zero => exact ⟨0, Submodule.zero_mem _⟩
  | add _ _ _ _ hi hj =>
    obtain ⟨u,hu⟩ := hi
    obtain ⟨w,hw⟩ := hj
    exact ⟨u+w, Submodule.add_mem _ hu hw⟩
  | smul z _ _ hi =>
    obtain ⟨u,hu⟩ := hi
    exact ⟨z • u, Submodule.smul_mem _ z hu⟩

omit [Fintype R] in
theorem replacement_before (h : (u,v) ∈ replacement C R b s F) :
    v ∈ sector C R (b.before s.val) := by
  change (u,v).2 ∈ _
  generalize (u,v) = z at *
  induction h using Submodule.span_induction with
  | mem z hz =>
    rcases hz with ⟨A,hA,r,x,rfl⟩
    exact atom_mem hA _ _
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ hi hj => exact Submodule.add_mem _ hi hj
  | smul z _ _ hi => exact Submodule.smul_mem _ z hi

theorem replacement_unique [Nonempty E] (hu : (u,v) ∈ replacement C R b s F)
    (hw : (w,v) ∈ replacement C R b s F) : u = w := by
  have h0 : (u-w,0) ∈ replacement C R b s F := by
    have he : (u-w,v-v) ∈ replacement C R b s F := Submodule.sub_mem _ hu hw
    rwa [sub_self] at he
  let G : Unit → E → CMatrix T := fun _ => F
  have hf := row_estimate (u := fun _ => u-w) (v := fun _ => 0)
    (Bound.of_norm (rowTable G)) (fun _ => h0)
  simp only [Fintype.sum_unique, weight_zero, mul_zero] at hf
  have hz := hf.antisymm (weight_nonneg _)
  rw [← weight_l2, sq_eq_zero_iff, norm_eq_zero] at hz
  apply sub_eq_zero.mp
  apply (EuclideanSpace.equiv (Space C E R) ℂ).symm.injective
  rwa [map_zero]

variable [Nonempty E]

def replaceOn (C : Comb T X Y n) (R : Type) [Fintype R] [DecidableEq R] (b : Base T E n)
    (s : Fin n) (F : E → CMatrix T) :
    sector C R (b.before s.val) →ₗ[ℂ] (Space C E R → ℂ) where
  toFun v := (replacement_exists v.property F).choose
  map_add' u v := replacement_unique (replacement_exists (u+v).property F).choose_spec
    (Submodule.add_mem _ (replacement_exists u.property F).choose_spec
      (replacement_exists v.property F).choose_spec)
  map_smul' z v := replacement_unique (replacement_exists (z • v).property F).choose_spec
    (Submodule.smul_mem _ z (replacement_exists v.property F).choose_spec)

def replaceMap (C : Comb T X Y n) (R : Type) [Fintype R] [DecidableEq R] (b : Base T E n)
    (s : Fin n) (F : E → CMatrix T) :
    (Space C E R → ℂ) →ₗ[ℂ] (Space C E R → ℂ) :=
  (replaceOn C R b s F).exists_extend.choose

theorem replaceMap_eq (h : (u,v) ∈ replacement C R b s F) :
    replaceMap C R b s F v = u := by
  let w : sector C R (b.before s.val) := ⟨v,replacement_before h⟩
  have he : replaceMap C R b s F v = replaceOn C R b s F w :=
    LinearMap.congr_fun (replaceOn C R b s F).exists_extend.choose_spec w
  rw [he]
  exact replacement_unique (replacement_exists w.property F).choose_spec h

theorem replaceMap_mem (hv : v ∈ sector C R (b.before s.val)) (F : E → CMatrix T) :
    (replaceMap C R b s F v,v) ∈ replacement C R b s F := by
  obtain ⟨u,hu⟩ := replacement_exists hv F
  rwa [replaceMap_eq hu]

theorem replaceMap_atom {A : Family T E n} (hA : b.before s.val A)
    (F : E → CMatrix T) (r : R) (x : X) :
    replaceMap C R b s F (atom C A r x) = atom C (update A s F) r x :=
  replaceMap_eq (replacement_atom hA r x F)

theorem replaceMap_touch (hv : v ∈ sector C R (b.before s.val)) (ht : t < s)
    (F : E → CMatrix T) (M : Matrix (S × E) (R × E) ℂ) :
    replaceMap C S b s F (touch C t M v) = touch C t M (replaceMap C R b s F v) :=
  replaceMap_eq (replacement_touch (replaceMap_mem hv F) ht M)

end QuantumSwitch.Accuracy.Lower.Frame
