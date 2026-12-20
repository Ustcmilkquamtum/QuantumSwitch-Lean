import Accuracy.Lower.Rare.VacancyBound
import Accuracy.Lower.Rare.PhysicalWindow

/-!
# Support of a fixed-pattern vacancy vector

A nonzero term can use only embedded clean Kraus indices at the
other clean positions. This is required by the coherent Gram comparison.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare.Experiment

open QIT Matrix Finset
open QuantumSwitch.Accuracy.Lower.FlagWindow (positions)
open QuantumSwitch.Paper.Lower.Pattern (pair pair_other tracks)
open QuantumSwitch.Paper.Lower.Environment (lines_zero)

variable {k n r a d : ℕ} [NeZero k] (G : Experiment k r n)
    (C : Protocol k n) (ω : Pattern n) (b : Bit) {s t j : Fin n}

theorem clean_output (z : RecordSpace C) (h : ω j = clean)
    (hz : portion C ω (G.output C b) z ≠ 0) :
    ∃ x, z.1.1 j = G.N.embedding x := by
  have he : pattern z.1.1 = ω := by
    by_contra he
    exact hz (ite_eq_right he)
  have hf : (z.1.1 j).1 = clean := (congrFun he j).trans h
  apply G.clean_exact (side G.D j) j (mem_sites.mpr rfl) _ hf
  intro hu
  have hh := lines_zero (c := C) G.run.family j z.1.1 z.1.2 hu
  apply hz
  simp only [portion,he,ite_true,output,selected,sectorVec,piece,actual,physical,hh,
    Matrix.zero_apply,mul_zero]

theorem gap_vacant (z : Log C) (hz : G.gaps C ω b s t z ≠ 0) :
    z.1 s = choices k ∧ z.1 t = choices k := by
  by_contra h
  exact hz (by simp [gaps,hole,h])

theorem gap_clean (z : Log C) (hz : G.gaps C ω b s t z ≠ 0) (hj : ω j = clean)
    (hs : j ≠ s) (ht : j ≠ t) : ∃ x, z.1 j = G.N.embedding x := by
  by_contra h
  apply hz
  rw [gaps,Pi.smul_apply,smul_eq_mul,hole]
  split
  · refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ ?_)
    refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ =>
      Finset.sum_eq_zero fun x _ => ?_
    by_contra hn
    have he : switched ω s t j = clean := by rw [switched,pair_other hs ht,hj]
    obtain ⟨i,hi⟩ := G.clean_output C _ b _ he hn
    exact h ⟨i,(pair_other hs ht _ _ _).symm.trans hi⟩
  exact mul_zero _

theorem gap_support (ha : (positions G.D clean ω).card = a+1)
    (hd : (positions G.Dᶜ clean ω).card = d+1) :
    (tracks _ _ (separated ω G.D) ha hd).Supported G.N.embedding (choices k) (G.gaps C ω b) := by
  let L := tracks _ _ (separated ω G.D) ha hd
  have hl (p : Fin (a+1)) : ω (L.left p) = clean :=
    (Finset.mem_filter.mp ((positions G.D clean ω).orderEmbOfFin_mem ha p)).2
  have hr (t : Fin (d+1)) : ω (L.right t) = clean :=
    (Finset.mem_filter.mp ((positions G.Dᶜ clean ω).orderEmbOfFin_mem hd t)).2
  intro p t z hz
  exact ⟨G.gap_vacant C ω b z hz,
    fun i hi => G.gap_clean C ω b z hz (hl i) (L.left.injective.ne hi) (L.sep i t),
    fun i hi => G.gap_clean C ω b z hz (hr i) (L.sep p i).symm (L.right.injective.ne hi)⟩

end QuantumSwitch.Accuracy.Lower.Rare.Experiment
