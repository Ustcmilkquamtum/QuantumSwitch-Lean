import Paper.Lower.Sharp.Weak
import Paper.Lower.Estimate.Energy

/-!
# The two mixed terms at a fixed replacement pattern

The coefficient array on the other control has exactly the lowered
degrees. Swapping the two independent Haar variables gives the second
estimate without altering the schedule.
-/

namespace QuantumSwitch.Paper.Lower.Sharp

open QIT Matrix MeasureTheory Finset
open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Estimate Haar
open scoped ComplexConjugate Matrix.Norms.L2Operator
noncomputable section

variable {E I : Type} [Fintype E] [DecidableEq E] [Nonempty E] [Fintype I]

structure Controlled (f : Pairs E → ℝ) : Prop where
  regular : Continuous f
  bound : (∫ X, f X ∂law E) ≤ 0

theorem Controlled.add {f g : Pairs E → ℝ} (hf : Controlled f) (hg : Controlled g) :
    Controlled (fun X => f X + g X) := by
  refine ⟨hf.regular.add hg.regular,?_⟩
  rw [integral_add (pair_integrable hf.regular) (pair_integrable hg.regular)]
  exact add_nonpos hf.bound hg.bound

theorem Controlled.swap {f : Pairs E → ℝ} (hf : Controlled f) :
    Controlled (fun X : Pairs E => f X.swap) := by
  refine ⟨hf.regular.comp continuous_swap,?_⟩
  rw [← integral_prod_swap]
  exact hf.bound

def charge (s C : ℝ) (a b : I → ℂ) : ℝ :=
  2 * (overlap a b).re - s * (weight a + C)

theorem charge_perm (s C : ℝ) (a b : I → ℂ) (e : I ≃ I) :
    charge s C a b = charge s C (fun i => a (e i)) (fun i => b (e i)) := by
  unfold charge overlap weight
  rw [e.sum_comp (fun i => conj (a i) * b i), e.sum_comp (fun i => ‖a i‖^2)]

theorem charge_control {s C : ℝ} (a b : I → Cont E)
    (h : 2 * ‖∑ i, bip (a i) (b i)‖ ≤ s * (sqSum a + C)) :
    Controlled (fun X => charge s C (fun i => a i X) (fun i => b i X)) := by
  have hc (i : I) : Continuous (fun X => conj (a i X) * b i X) :=
    (Complex.continuous_conj.comp (a i).continuous).mul (b i).continuous
  have hl : Continuous (fun X => ∑ i, conj (a i X) * b i X) :=
    continuous_finsetSum _ fun i _ => hc i
  have hr : Continuous (fun X => ∑ i, ‖a i X‖^2) :=
    continuous_finsetSum _ fun i _ => (a i).continuous.norm.pow 2
  have hi : Continuous (fun X => (∑ i, conj (a i X) * b i X).re) :=
    Complex.continuous_re.comp hl
  have hu : Integrable (fun X => (∑ i, ‖a i X‖^2) + C) (law E) :=
    (pair_integrable hr).add (integrable_const C)
  refine ⟨(continuous_const.mul hi).sub (continuous_const.mul (hr.add continuous_const)),?_⟩
  have he : (∫ X, (∑ i, conj (a i X) * b i X).re ∂law E) =
      (∫ X, (∑ i, conj (a i X) * b i X) ∂law E).re := integral_re (pair_integrable hl)
  unfold charge overlap weight
  dsimp only
  rw [integral_sub ((pair_integrable hi).const_mul 2)
    (hu.const_mul s), integral_const_mul,
    integral_const_mul,integral_add (pair_integrable hr) (integrable_const C),
    integral_const,probReal_univ,one_smul,← sqSum_integral,he,
    integral_finsetSum _ (fun i _ => pair_integrable (hc i))]
  simp_rw [← bip_def]
  exact sub_nonpos.mpr ((mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by norm_num)).trans h)

variable {K R : Type} [Fintype K] [DecidableEq K] [Nonempty K]
  [Fintype R] [DecidableEq R] [Nonempty R]
  (ι : K ↪ K × R) {n m q : ℕ} {F : I → Coeffs K R} {C : ℝ}

theorem charge_forward (H : OrbitBounds ι C) (hr : 2 ≤ Fintype.card R)
    (hf : ∀ t a b, BiHom n m (F t a b)) (hb : ∀ Y, ∑ t, sizeAt ι (F t) Y ≤ 1)
    (hn : n ≤ q) (hm : m ≤ q)
    (P : I × R × R → BiPoly (K × R) K) (hp : ∀ t, Lowered n m (P t)) :
    Controlled (fun X : Pairs (K × R) =>
      charge (rate (Fintype.card K) (Fintype.card R) q) C
        (fun t => bvalue (cols ι X.1) (cols ι X.2) (P t))
        (fun t => factor K R * defect0 (F t.1) (cols ι X.1) (cols ι X.2) t.2.1 t.2.2)) := by
  have h := charge_control _ _ (chain_weak ι H hr hf hb hn hm P hp)
  simpa only [ContinuousMap.smul_apply,ContinuousMap.sub_apply,smul_eq_mul,chain_apply,ev_apply,
    defect0,amplitude0,cols,Matrix.submatrix_apply,id_eq] using h

theorem charge_backward (H : OrbitBounds ι C) (hr : 2 ≤ Fintype.card R)
    (hf : ∀ t a b, BiHom n m (F t a b)) (hb : ∀ Y, ∑ t, sizeAt ι (F t) Y ≤ 1)
    (hn : n ≤ q) (hm : m ≤ q)
    (P : I × R × R → BiPoly (K × R) K) (hp : ∀ t, Lowered n m (P t)) :
    Controlled (fun X : Pairs (K × R) =>
      charge (rate (Fintype.card K) (Fintype.card R) q) C
        (fun t => bvalue (cols ι X.1) (cols ι X.2) (P t))
        (fun t => factor K R * defect1 (F t.1) (cols ι X.1) (cols ι X.2) t.2.1 t.2.2)) := by
  let e : I × R × R ≃ I × R × R := Equiv.prodCongr (Equiv.refl I) (Equiv.prodComm R R)
  let Q (t : I × R × R) := exchange (P (e t))
  have hq (t) : Lowered m n (Q t) :=
    ⟨(hp (e t)).1.exchange_degree, fun hz => by unfold Q; rw [(hp _).2 hz.symm,map_zero]⟩
  have h := (charge_forward ι H hr (F := fun t => exchanged (F t))
    (fun t a b => (hf t a b).exchange_degree)
    (fun Y => by simpa only [exchange_size] using hb Y.swap) hm hn Q hq).swap
  convert h using 1
  funext X
  rw [charge_perm _ _ _ _ e]
  simp only [Q,e,Equiv.prodCongr_apply,Prod.map,Equiv.refl_apply,Equiv.prodComm_apply,
    Prod.fst_swap,Prod.snd_swap,defect0,defect1,amplitude0,amplitude1,
    exchange_open (hf _),exchange_value,exchanged]

end

end QuantumSwitch.Paper.Lower.Sharp
