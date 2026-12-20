import Accuracy.Erasure.Direct.Visible

/-!
# All three score tests from a single intervention

No simulation property is assumed on a conditional history. Both
marginals come from the same joint experiment. The Bell tests retain
their additive error ε, and the dephased private records have error
at most 8√ε.
-/

open Matrix QIT
open scoped ComplexOrder MatrixOrder Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Erasure.Direct
open Circuit Cut

open Score

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  {T E J : Register} {S : Type} [DecidableEq S] {Ω : Finset S}
  {c : Provider (homPorts S T) T (T.tensor E) T Ω}
  (D : J → Stage T (T.tensor E) T) (hd : Stages c J D)
  (V : ReferenceIsometry I T) (e x₀ : T) (K L : CMatrix I)
  {A : Channel T T} {μ : DilationLaw A E} {ε : ℝ}

include hd

theorem private_records (hf : A.map = (resetTrial V e x₀ K L).run)
    (hs : JointErrorAt μ (wait (T.tensor E) T) (use c A) ε) :
    ∑ u, traceNorm (decouple (hidden (records D V e x₀ K L u))) ≤ 8 * Real.sqrt ε := by
  simp only [records, split_hidden]
  exact private_bound (J := Hist D) (C := fun u => (T × E) × mem D u)
    (R := fun u => Words (path D u).m I) hs V x₀
    (fun u => suffix (T := T) (W := T.tensor E) (H := mem D u) ((D u.1).later A))
    (fun u => (path D u).eval (resetTrial V e x₀ K L))
    (actual D hd _ A hf)

theorem public_records (hf : A.map = (resetTrial V e x₀ K L).run)
    (hs : JointErrorAt μ (wait (T.tensor E) T) (use c A) ε)
    {F : CMatrix (I × T)} (hF : Good F) :
    |(F * view (records D V e x₀ K L)).trace.re -
      (F * reference A.map (bell V)).trace.re| ≤ ε := by
  have hg := good_lift (reveal I T E) hF
  have hb := test_bound hs (send (bell V) x₀) ((send_mass _ _).trans (bell_mass V)) hg
    (b := (F * reference A.map (bell V)).trace) (by
      intro v
      rw [trace_lift]
      exact congrArg (fun M => (F * M).trace)
        ((public_ideal v.iso (bell V) x₀).trans (by rw [v.realizes])))
  rw [trace_lift, actual D hd _ A hf, reference_sum] at hb
  have hep : publicPart (T := T) (E := E)
      (∑ u : Hist D, reference (resume (T := T) (E := E) (H := mem D u)
        ((path D u).eval (resetTrial V e x₀ K L)) ((D u.1).later A)) (send (bell V) x₀)) =
      view (records D V e x₀ K L) := by
    rw [public_sum]
    exact Finset.sum_congr rfl fun u _ =>
      public_resume (T := T) (E := E) (H := mem D u) _ _ _ _
  rw [← hep]
  exact hb

theorem three_tests (hp : Code.perp V = Matrix.single e e 1) (he : Outside V e)
    (hε : 0 ≤ ε)
    (hs : ∀ A : Channel T T, ∃ μ : DilationLaw A E,
      JointErrorAt μ (wait (T.tensor E) T) (use c A) ε)
    {p : ℝ} (h₀ : 0 < p) (h₁ : p ≤ 1/8) (ht : Test p K L) :
    Measurements V 1 8 ε p Ω.card K L (records D V e x₀ K L) := by
  have hsum : Kᴴ * K + Lᴴ * L = 1 := by rw [ht.complete, sub_add_cancel]
  let A := resetChannel V e x₀ K L hsum hp
  have hf : A.map = (resetTrial V e x₀ K L).run := reset_run V e x₀ K L hsum hp
  have hid : reference A.map (bell V) = ideal V e K L := reset_ideal V e x₀ K L hsum hp he
  obtain ⟨μ,hj⟩ := hs A
  constructor
  · rw [← Complex.re_sum, weight D hd V e x₀ K L A hf]
    exact bell_mass V
  · have hr : Rare (T := T) (resetTrial V e x₀ K L).erased (2*p) :=
      trial_rare V e K L (by positivity) ht.upper
    refine (count D hd V e x₀ K L A hf (by positivity) hr).trans ?_
    change (Ω.card : ℝ) * (2*p) * mass (bell V) ≤ _
    rw [bell_mass]
    exact le_of_eq (by ring)
  · exact private_records D hd V e x₀ K L hf hj
  · have hb := public_records D hd V e x₀ K L hf hj (good_off V)
    rw [hid, off_ideal V e K L he] at hb
    linarith [(abs_le.mp hb).2]
  · have hk : 0 < (code K).trace.re := by linarith [code_trace_sum ht, (code_trace ht).2]
    have hb := public_records D hd V e x₀ K L hf hj (good_gap V hk)
    rw [hid, gap_ideal V e K L he hk, Matrix.trace_zero, Complex.zero_re] at hb
    linarith [(abs_le.mp hb).2]

end QuantumSwitch.Accuracy.Erasure.Direct
