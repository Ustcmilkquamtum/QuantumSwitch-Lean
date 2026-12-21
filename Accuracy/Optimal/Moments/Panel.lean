import Accuracy.Optimal.Moments.ProbeScore

/-! # One finite family of Laplace probes works simultaneously for every outcome -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Lower Lower.Frame Shared Gaussian
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace

variable {k : ℕ} {ℓ : ℝ}

structure Panel (k : ℕ) (ℓ : ℝ) where
  I : Register
  test : I → CMatrix (Data k)
  tested : ∀ i, Tested ℓ (test i)
  size : Fintype.card I ≤ 4 * 9^(4*k)
  detect : ∀ (x : Sample k) (b : ℝ), 0 ≤ b →
    (∀ i, tiltScore (test i) x ≤ b) →
    ∀ c e, ‖portion (collectiveK x) c e‖ ≤ 8*b*den ℓ c e

namespace Panel
variable {s : Finset (Vec (Fin k))} (hs : TestNet s)

def axes (hs : TestNet s) (c : Bit) (v w : s) : Axes k where
  dir i := if i = c then v.val.ofLp else w.val.ofLp
  unit i := by
    split
    · exact Gaussian.unit_length (hs.unit _ v.property)
    exact Gaussian.unit_length (hs.unit _ w.property)

def probe (hs : TestNet s) (ℓ : ℝ) (c e : Bit) (v w : s) :=
  if c = e then (axes hs c v w).radial c (-(1/(2*ℓ^2)))
  else (axes hs c v w).tilt c e (-(1/ℓ))

theorem probe_tested (c e : Bit) (v w : s) :
    Tested ℓ (probe hs ℓ c e v w) := by
  unfold probe
  split
  · exact Or.inl ⟨_,_,rfl⟩
  · rename_i h
    exact Or.inr ⟨_,_,_,h,rfl⟩

theorem detect_of_probe (hℓ : 0 < ℓ) (x : Sample k) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ c e v w, tiltScore (probe hs ℓ c e v w) x ≤ b) (c e : Bit) :
    ‖portion (collectiveK x) c e‖ ≤ 8*b*den ℓ c e := by
  have hd (v w : s) :
      tiltScore ((axes hs c v w).radial c (-(1/(2*ℓ^2)))) x ≤ b := by
    simpa only [probe,ite_true] using h c c v w
  by_cases hc : c = e
  · subst e
    rw [den,ite_eq_left rfl,show 8*b*ℓ^2 = 4*(2*b*ℓ^2) by ring]
    refine portion_diag hs (collectiveK_pos x).posSemidef c (by positivity) ?_
    intro v hv
    let a : s := ⟨v,hv⟩
    have he := (axes hs c a a).diagonal_test x c hℓ (hd a a)
    rw [Axes.moment_inner] at he
    simpa only [axes,ite_true,a,WithLp.toLp_ofLp] using he
  rw [den,ite_eq_right hc,show 8*b*ℓ = 4*(2*b*ℓ) by ring]
  refine portion_cross hs _ _ _ (by positivity) ?_
  intro v hv w hw
  let a : s := ⟨v,hv⟩
  let d : s := ⟨w,hw⟩
  have hp := h c e a d
  rw [probe,ite_eq_right hc] at hp
  have he := (axes hs c a d).cross_test x c e hℓ hb (hd a d) hp
  rw [Axes.moment_inner] at he
  simpa only [axes,ite_true,ite_eq_right (Ne.symm hc),a,d,WithLp.toLp_ofLp] using he

theorem exists_panel (k : ℕ) (hℓ : 0 < ℓ) : Nonempty (Panel k ℓ) := by
  classical
  obtain ⟨s,hs,hcard⟩ := Gaussian.vec_net (Fin k)
  rw [Fintype.card_fin] at hcard
  let I : Register := Register.of (Bit × Bit × s × s)
  refine ⟨⟨I,fun i => probe hs ℓ i.1 i.2.1 i.2.2.1 i.2.2.2,
    fun _ => probe_tested hs _ _ _ _,?_,?_⟩⟩
  · change Fintype.card (Bit × Bit × s × s) ≤ _
    simp only [Fintype.card_prod,Fintype.card_coe,Bit,Fintype.card_fin]
    have h : s.card*s.card ≤ 9^(2*k)*9^(2*k) := Nat.mul_le_mul hcard hcard
    rw [← pow_add,show 2*k+2*k = 4*k by omega] at h
    omega
  · intro x b hb h
    exact detect_of_probe hs hℓ x b hb (fun c e v w => h (c,e,v,w))

end Panel
end QuantumSwitch.Accuracy.Optimal.Moments
