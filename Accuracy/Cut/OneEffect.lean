import Accuracy.Cut.FlagIdeal
import Accuracy.Cut.Once

/-!
# The one-query effect inequality

The same operation through the cut is used for all three choices of
the second channel. No conditioning on the eventual query time occurs.
-/

open Matrix QIT
open scoped Kronecker MatrixOrder ComplexOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Cut
open Score

variable {T J : Register} {I : Type} [Fintype I] [DecidableEq I]
  (V : ReferenceIsometry I T)

def desired (A : Channel T T) (s : Fin 2) : CMatrix (I × T) :=
  if s = 0 then reference A.map (bell V) else pure (bell V)

theorem pure_identity (P : Matrix T I ℂ) :
    reference (Channel.idChannel T).map P = pure P := by
  change reference (MatrixMap.ofKraus (fun _ : Unit => (1 : CMatrix T))) _ = _
  rw [reference_kraus,Fintype.sum_unique,Matrix.one_mul]

theorem correct_test (s : Fin 2) (A B : Channel T T)
    (ha : A.map.comp B.map = B.map) (D E : CMatrix T)
    (he : ∀ X, (D * B.map X).trace = (E * X).trace) :
    probe (target (T := T) D) (qSwitch A B).map (prepare V s) =
      pick E (desired V A s) := by
  rw [prepare,ideal_target,desired]
  split
  · rw [← probe_eq A.completelyPositive]
    ext i j
    rw [probe_entry,probe_entry, LinearMap.comp_apply, he]
  · rw [ha, ← pure_identity, ← probe_eq (Channel.idChannel T).completelyPositive]
    ext i j
    rw [probe_entry,probe_entry,he]
    simp [Channel.idChannel,MatrixMap.ofKraus]

theorem wrong_ideal (s : Fin 2) (A : Channel T T) (u : T)
    (hu : A.map (flag u) = flag u) (D : CMatrix T) (hd : D * flag u = 0) :
    probe (target (T := T) D) (qSwitch A (certain u)).map (prepare V s) = 0 := by
  rw [correct_test V s A (certain u) (flag_orders hu 1) D 0
    (fun X => by rw [certain_hit _ _ _ hd,Matrix.zero_mul,Matrix.trace_zero])]
  ext
  simp [pick_entry]

theorem right_ideal (s : Fin 2) (A : Channel T T) {u v : T} (hne : u ≠ v)
    (hu : A.map (flag u) = flag u) (hv : A.map (flag v) = flag v) {E : CMatrix T}
    (he : Good E) :
    probe (target (T := T) (flag v)) (qSwitch A (binary u v E he)).map (prepare V s) =
      pick E (desired V A s) := by
  apply correct_test _ _ _ _ _ _ _ (binary_hit hne E he)
  change A.map.comp (outcome v E + outcome u (1-E)) = outcome v E + outcome u (1-E)
  rw [LinearMap.comp_add,flag_orders hv,flag_orders hu]

variable {S : Type} [DecidableEq S] {a : S → Bool} {Ω : Finset S}
  {c : Machine S T Ω} {D : Events T J} {ε : ℝ} [Nonempty I]

theorem Routes.one_effect (d : Routes a c J D) (hn : num (other a) Ω = 1)
    (h : Simulates a c 0 ε) (F : Trial T I) (A : Channel T T) (ha : A.map = F.run)
    {u v : T} (hne : u ≠ v) (hu : A.map (flag u) = flag u)
    (hv : A.map (flag v) = flag v) (s : Fin 2) {E : CMatrix T} (he : Good E) :
    traceNorm (pick E ((∑ j, visible ((D j).before F (prepare V s))) - desired V A s)) ≤
      4 * ε := by
  have hc (B : Channel T T) : CompleteBound (process a c A B) (qSwitch A B) ε := h A B
  have hf := target_good (T := T) (flag_good v)
  refine (once D F A (prepare V s)).effect u v he hf _ ?_ ?_ ?_
  · have hw := probe_weight hf (hc (certain u)) (prepare V s) (prepare_mass V s)
    rw [d.process_once hn F A ha,wrong_ideal V s A u hu _ (flag_off hne),
      Matrix.trace_zero,Complex.zero_re,sub_zero] at hw
    exact (le_abs_self _).trans hw
  · have hw := probe_weight hf.compl (hc (certain v)) (prepare V s) (prepare_mass V s)
    rw [d.process_once hn F A ha,← target_sub,wrong_ideal V s A v hv _
      (by rw [Matrix.sub_mul,Matrix.one_mul,flag_same,sub_self]),
      Matrix.trace_zero,Complex.zero_re,sub_zero,target_sub] at hw
    exact (le_abs_self _).trans hw
  · have hw := probe_error hf (hc (binary u v E he)) (prepare V s) (prepare_mass V s)
    rwa [d.process_once hn F A ha,right_ideal V s A hne hu hv he] at hw

end QuantumSwitch.Accuracy.Cut
