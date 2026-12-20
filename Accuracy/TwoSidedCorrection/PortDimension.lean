import Accuracy.TwoSidedCorrection.PortTrace
import Accuracy.TwoSidedCorrection.OrthogonalSystem
import QuantumSwitch.Young.HookContent

/-!
# Dimension and completeness of all removable-row images

The dimension argument before (85) uses the trace of the ordered Bell projection, together
with the hook-content ratio. This argument also proves that the images
exhaust a sector, without assuming an abstract decomposition of its dual.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Ports

open Matrix Young Young.Bell Finset
open scoped Kronecker

noncomputable section

variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T] {n d i : ℕ}
  {μ ν : YoungDiagram}

structure Full (d : ℕ) (ν : YoungDiagram) : Prop where
  height : ν.colLen 0 ≤ d
  removable : ∀ i ∈ range d, Down ν i

theorem Full.shrink_height (h : Full d ν) (hi : i ∈ range d) :
    (shrink ν i).colLen 0 ≤ d :=
  (le_max_left _ _).trans ((add_shrink (h.removable i hi)).height.symm.le.trans h.height)

theorem Full.shrink_size (h : Full d ν) (hn : ν.card = n+1) (hi : i ∈ range d) :
    (shrink ν i).card = n :=
  Nat.succ.inj ((add_shrink (h.removable i hi)).size.symm.trans hn)

theorem Full.branch (h : Full d ν) (hi : i ∈ range d) : Branch (shrink ν i) ν :=
  ⟨_, add_shrink (h.removable i hi)⟩

theorem Full.sum_dimensions (h : Full d ν) :
    ∑ i ∈ range d, (weyl d (shrink ν i) : ℂ) = d * (weyl d ν : ℂ) := by
  have hs : ∑ i ∈ range d, weylR d (shrink ν i) = (d : ℝ) * weylR d ν := by
    have ha (i : ℕ) (hi : i ∈ range d) :=
      (add_shrink (h.removable i hi)).weylR_down h.height
    rw [sum_congr rfl ha, ← Finset.mul_sum, (moments (-1) (node_injective ν) (range d)).1,
      card_range, mul_comm]
  simp only [weyl_complex, ← Complex.ofReal_sum, hs, Complex.ofReal_mul, Complex.ofReal_natCast]

theorem dimension_ratio (hd : 0 < d) (hm : μ.colLen 0 ≤ d) (hb : Branch μ ν)
    (hn : μ.card = n) :
    (weyl d ν : ℂ) / ((d : ℂ) * weyl d μ) =
      eigenvalue d μ ν * specht ν / (((n : ℂ) + 1) * specht μ) := by
  have hh := congrArg Complex.ofReal (hook_ratio hd hm hb)
  rw [hn] at hh
  push_cast at hh
  simpa only [eigenvalue, Int.cast_sub] using hh

theorem eigenvalue_ne_zero (hd : 0 < d) (hm : μ.colLen 0 ≤ d) (hv : ν.colLen 0 ≤ d)
    (hb : Branch μ ν) : eigenvalue d μ ν ≠ 0 := by
  have hu : (weyl d ν : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (weyl_pos hv).ne'
  have hw : (weyl d μ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (weyl_pos hm).ne'
  have hp : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  intro he
  have hh := dimension_ratio hd hm hb rfl
  rw [he, zero_mul, zero_div] at hh
  exact div_ne_zero hu (mul_ne_zero hp hw) hh

theorem image_dimension (hn : μ.card = n) (hm : μ.colLen 0 ≤ Fintype.card T)
    (hv : ν.colLen 0 ≤ Fintype.card T) (hb : Branch μ ν) :
    (image T n μ ν).trace = (weyl (Fintype.card T) μ : ℂ) * specht ν := by
  have hh := eigenvalue_ne_zero Fintype.card_pos hm hv hb
  have hn' : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hf : (specht μ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (specht_pos μ).ne'
  rw [image_trace, weight_trace_ratio (lastPort_ratio hn hb),
    dimension_ratio Fintype.card_pos hm hb hn, schur_trace hn]
  field_simp

def rowImage (T : Type) [Fintype T] [DecidableEq T] (n : ℕ) (ν : YoungDiagram) (i : ℕ) :=
  image T n (shrink ν i) ν

theorem Full.system (h : Full (Fintype.card T) ν) :
    OrthogonalSystem (range (Fintype.card T)) (rowImage T n ν) where
  adjoint _ _ := image_adj _ _
  square _ _ := image_square _ _
  orthogonal i hi j hj hij :=
    image_orthogonal (Or.inl (fun he =>
      hij (shrink_injective (h.removable i hi) (h.removable j hj) he)))

theorem Full.resolution (h : Full (Fintype.card T) ν) (hn : ν.card = n+1) :
    ∑ i ∈ range (Fintype.card T), rowImage T n ν i = sector T n ν := by
  apply h.system.resolution (sector_adj _) (sector_square _) (fun _ _ => image_sector _ _)
  have he (i : ℕ) (hi : i ∈ range (Fintype.card T)) :
      (rowImage T n ν i).trace =
        (weyl (Fintype.card T) (shrink ν i) : ℂ) * specht ν :=
    image_dimension (h.shrink_size hn hi) (h.shrink_height hi) h.height (h.branch hi)
  rw [sum_congr rfl he, ← Finset.sum_mul, h.sum_dimensions, sector, Matrix.trace_kronecker,
    Matrix.trace_one, schur_trace hn, mul_assoc]

end

end QuantumSwitch.Accuracy.TwoSided.Ports
