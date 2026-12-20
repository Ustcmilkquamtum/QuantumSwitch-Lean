import QuantumSwitch.Stinespring.Port.Scaled
import QuantumSwitch.Stinespring.Port.Sine.Choice
import QuantumSwitch.Stinespring.Port.Depolarization
import QuantumSwitch.Stinespring.Port.Synthesis
import QuantumSwitch.Young.HookContent

/-!
# Finite port bounds for the two common-dilation tasks

The hook-content ratio and the one-box compression evaluate the fidelity
of the central sine resource exactly. A positive sector attaining the
finite average is chosen before either channel or tester is given.
The known maps below use a single parallel bank of ordinary queries.

Source: Accuracy Note, Section 2, Eqs. (sine-resource)–(oneupper).
-/

namespace QuantumSwitch.Port

open QIT Matrix Young Young.Bell Real
open scoped Classical Kronecker

noncomputable section

variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T] {ε : ℝ}
  {n : ℕ} {w : YoungDiagram → ℝ} {μ ν : YoungDiagram}

theorem trace_coeff (n : ℕ) {k : ℝ} (hk : 0 < k)
    (hw : ∀ μ, w μ ≠ 0 → μ.colLen 0 ≤ Fintype.card T) :
    ((central T n (coeff (weyl (Fintype.card T)) specht k w))ᴴ *
      central T n (coeff (weyl (Fintype.card T)) specht k w)).trace =
        (((∑ μ ∈ shapes n, w μ ^ 2) / k : ℝ) : ℂ) := by
  apply scaled_trace _ _ _ _ _ _ hk
  intro μ hμ h
  exact ⟨schur_trace (mem_shapes.mp hμ), weyl_pos (hw μ h), specht_pos μ⟩

theorem resource_trace (hw : ∀ μ, w μ ≠ 0 → μ.colLen 0 ≤ Fintype.card T)
    (hm : Sine.mass n w = 1) :
    ((central T (n+1) (coeff (weyl (Fintype.card T)) specht 1 w))ᴴ *
      central T (n+1) (coeff (weyl (Fintype.card T)) specht 1 w)).trace = 1 := by
  rw [trace_coeff _ one_pos hw, div_one]
  exact_mod_cast hm

theorem compressed_block (hw : ∀ μ, w μ ≠ 0 → μ.colLen 0 ≤ Fintype.card T)
    (hμ : μ ∈ shapes n) (ν : YoungDiagram) :
    ((coeff (weyl (Fintype.card T)) specht 1 w ν : ℂ) *
      (√(height (Fintype.card T) μ ν) : ℂ)⁻¹) •
        ((lastPort T n)ᴴ * component T n μ ν) =
    ((if Branch μ ν then
      w ν / √(((Fintype.card T : ℝ) * ↑(n+1 : ℕ)) * weyl (Fintype.card T) μ * specht μ)
      else 0 : ℝ) : ℂ) • schur T n μ := by
  by_cases hb : Branch μ ν
  · rw [ite_eq_left hb]
    by_cases hz : w ν = 0
    · simp [coeff, hz]
    have hv := hw ν hz
    have hu := parent_height hb hv
    have hd : 0 < Fintype.card T := Fintype.card_pos
    have hr := hook_ratio hd hu hb
    rw [mem_shapes.mp hμ, ← Nat.cast_add_one] at hr
    rw [component, lift, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      lastPort_ratio (mem_shapes.mp hμ) hb, smul_smul, coeff, one_mul]
    congr 1
    simpa only [Complex.ofReal_natCast, height] using
      compress_factor (Nat.cast_pos.mpr (weyl_pos hu)) (Nat.cast_pos.mpr (weyl_pos hv))
        (Nat.cast_pos.mpr (specht_pos μ)) (Nat.cast_pos.mpr (specht_pos ν))
        (Nat.cast_pos.mpr hd) (Nat.cast_pos.mpr (Nat.succ_pos n)) hr (w ν)
  rw [ite_eq_right hb, component, lift, lastPort_zero hb, Matrix.mul_zero, smul_zero,
    Complex.ofReal_zero, zero_smul]

theorem compressed_coeff (n : ℕ)
    (hw : ∀ μ, w μ ≠ 0 → μ.colLen 0 ≤ Fintype.card T) :
    compressedFilter T n (coeff (weyl (Fintype.card T)) specht 1 w) =
      central T n (coeff (weyl (Fintype.card T)) specht
        ((Fintype.card T : ℝ) * ↑(n+1 : ℕ)) (Sine.children n w)) := by
  apply central_eq_of_apply
  intro μ hμ
  rw [central_apply T n _ hμ, coeff_sum, Complex.ofReal_sum, Finset.sum_smul,
    compressedFilter_apply]
  exact Finset.sum_congr rfl fun ν _ =>
    compressed_block hw hμ ν

theorem fidelity_coeff (hw : ∀ μ, w μ ≠ 0 → μ.colLen 0 ≤ Fintype.card T)
    (hm : Sine.mass n w = 1) :
    fidelity (Program.decode (retrieve (measurement T (n+1) (Nat.succ_pos _)) T)
      (resource _ (resource_trace hw hm)).state) =
      (Sine.score (Fintype.card T) n w : ℂ) := by
  have hd : 0 < Fintype.card T := Fintype.card_pos
  have hk : 0 < (Fintype.card T : ℝ) * ↑(n+1 : ℕ) := by positivity
  rw [fidelity_last,
    compressed_coeff n hw,
    trace_coeff _ hk
      (fun _ h => children_height hw h), Sine.score]
  have hd' : (Fintype.card T : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hn' : (↑(n+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_pos n).ne'
  rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_natCast, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv,
    Complex.ofReal_natCast]
  field_simp

theorem accurate_exists (hd : 2 ≤ Fintype.card T) (hε : 0 < ε) :
    ∃ (m : ℕ) (M : POVM (Fin m) (Sender T m)) (χ : State (Memory T T m)),
      m ≤ Fintype.card T * (Fintype.card T + 1) / 2 * ⌈π / √ε⌉₊ ∧ Accurate M χ ε := by
  obtain ⟨n,w,hn,_,hw,hm,he⟩ := Sine.profile_exists (lt_of_lt_of_le (by decide) hd) hε
  have hc := resource_trace hw hm
  have hf := fidelity_coeff hw hm
  exact ⟨n+1, measurement T (n+1) (Nat.succ_pos _), (resource _ hc).state,
    hn, accurate_central hd _ _ hc hf he⟩

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000

/-- A live first use and m port receivers share a single Haar variable. -/
theorem d_program (hd : 2 ≤ Fintype.card T) (hε : 0 < ε) :
    ∃ (m : ℕ) (R₀ H : Register)
      (U : Channel T (TensorPower T (m+1) × R₀))
      (V : Channel (TensorPower T (m+1) × R₀) ((T × (T × T)) × H))
      (read : Channel (T × H) (T × (T × T))),
      m ≤ Fintype.card T * (Fintype.card T + 1) / 2 * ⌈π / √ε⌉₊ ∧
      ∀ (A : Channel T T) (R P : Register) (N : Channel ((T × (T × T)) × R) (T × P)),
        JointErrorAt (DilationLaw.canonicalHaar A) N
          ((read.prod (Channel.idChannel P)).comp
            ((Program.between H N).comp
              ((V.comp (((A.tensorPower (m+1)).prod (Channel.idChannel R₀)).comp U)).prod
                (Channel.idChannel R)))) ε := by
  obtain ⟨m,M,χ,hm,h⟩ :=
    accurate_exists hd hε
  obtain ⟨R₀,H,U,V,read,hs⟩ := h.d_synthesis
  exact ⟨m,R₀,H,U,V,read,hm,hs⟩

/-- Storing m processed receivers suffices for coherent insertion into the switch. -/
theorem q_program (hd : 2 ≤ Fintype.card T) (hε : 0 < ε) :
    ∃ (m : ℕ) (R₀ H : Register)
      (U : Channel Unit (TensorPower T m × R₀))
      (V : Channel (TensorPower T m × R₀) H)
      (read : Channel (T × H) T),
      m ≤ Fintype.card T * (Fintype.card T + 1) / 2 * ⌈π / √ε⌉₊ ∧
      ∀ A B : Channel T T,
        CompleteBound (qSwitch (Program.decode read
          ((V.comp (((A.tensorPower m).prod (Channel.idChannel R₀)).comp U)).applyState
            State.unit)) B) (qSwitch A B) ε := by
  obtain ⟨m,M,χ,hm,h⟩ :=
    accurate_exists hd hε
  obtain ⟨R₀,H,U,V,read,hs⟩ := h.q_synthesis
  exact ⟨m,R₀,H,U,V,read,hm,hs⟩

end

end QuantumSwitch.Port
