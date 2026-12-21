import Accuracy.Optimal.Moderate.Deviation

/-!
# One normalized Gaussian integration by parts

The factor kept outside the current derivative is a single normalized
coordinate or conjugate coordinate. Its derivative gives the optional
diagonal term. All other terms pass to the next marked product.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open scoped Kronecker
namespace Prior
variable {k n : ℕ} {x : Draw k} {α p ε : ℝ} {hp : 0 ≤ p} {hu : p ≤ 1}
  {A B : Location k n} {X Y : Finset (Fin n)}

variable {D : Protocol k n} {R : Thresholds k}

variable {P Q : RecordOp k n} {m u : Pair k} {c : Packet D}

variable {F G : Draw k → ℂ} {J : Type} [Fintype J]

def pairing (law : Law k) (F G H : Draw k → ℂ) :=
  law.mean (fun x => F x * (G x * H x))

theorem pairing_flip (law : Law k) (F G H : Draw k → ℂ) :
    pairing law F G H = pairing law G F H :=
  law.mean_congr (fun _ _ => mul_left_comm _ _ _)

def linearEntry (neg : Bool) (j : Fin 3) (r : Pair k) (x : Draw k) :=
  if neg then coord x j r else conj (coord x j r)

theorem linearEntry_smooth (neg : Bool) (j : Fin 3) (r : Pair k) :
    ContDiff ℝ 1 (linearEntry neg j r) := by
  cases neg
  · exact conj_smooth (coord_smooth _ _)
  · exact coord_smooth _ _

theorem Good.linearEntry_le (hx : Good x) (neg : Bool) (j : Fin 3) (r : Pair k) :
    ‖linearEntry neg j r x‖ ≤ C := by
  cases neg <;> simpa [linearEntry] using hx.coord_le j r

theorem direction_mul (neg : Bool) (i : Axis k) (hF : DifferentiableAt ℝ F x)
    (hG : DifferentiableAt ℝ G x) :
    direction neg i (fun y => F y * G y) x =
      direction neg i F x * G x + F x * direction neg i G x := by
  cases neg
  · exact δ_mul _ hF hG
  · exact δbar_mul _ hF hG

def ratio (k : ℕ) (α : ℝ) : ℂ := (k:ℂ)⁻¹ * α

theorem paired_derivative (law : Law k) (neg : Bool) (i : Axis k)
    (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G)
    {c : ℂ} (hf : ∀ x, direction neg i F x = c)
    {U H : J → Draw k → ℂ} (hu : ∀ j, Continuous (U j)) (hh : ∀ j, Continuous (H j))
    (hd : ∀ x, direction neg i G x = ∑ j, ((α:ℂ) * U j x) * H j x) :
    (k:ℂ)⁻¹ * law.mean (fun x => direction neg i (fun y => F y * G y) x) =
      (k:ℂ)⁻¹ * c * law.mean G + ratio k α * ∑ j, pairing law F (U j) (H j) := by
  let Z (j : J) (x : Draw k) := F x * (U j x * H j x)
  have hz (j : J) : Continuous (Z j) := hF.continuous.mul ((hu j).mul (hh j))
  have he : (fun x => direction neg i (fun y => F y * G y) x) =
      fun x => c * G x + (α:ℂ) * ∑ j, Z j x := by
    funext x
    rw [direction_mul neg i (hF.differentiable one_ne_zero x)
      (hG.differentiable one_ne_zero x),hf,hd,Finset.mul_sum,Finset.mul_sum]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
    dsimp only [Z]
    ring
  have h1 : Continuous (fun x => c * G x) := continuous_const.mul hG.continuous
  have h2 : Continuous (fun x => (α:ℂ) * ∑ j, Z j x) :=
    continuous_const.mul (continuous_finsetSum _ (fun j _ => hz j))
  rw [he,law.mean_add h1 h2,
    law.mean_const_mul,law.mean_const_mul,law.mean_sum _ (f := Z) (fun j _ => hz j),
    mul_add,← mul_assoc,← mul_assoc]
  rfl

variable [NeZero k]

theorem paired_ibp (law : Law k) (neg : Bool) (a : Fin 3) (r : Pair k)
    (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G)
    {c : ℂ} (hf : ∀ x, direction neg (a,r) F x = c)
    {U H : J → Draw k → ℂ} (hu : ∀ j, Continuous (U j)) (hh : ∀ j, Continuous (H j))
    (hd : ∀ x, direction neg (a,r) G x = ∑ j, ((α:ℂ) * U j x) * H j x)
    {b : ℝ} (hb : ∀ x, Good x → ‖F x * G x‖ ≤ b) :
    Gap (pairing law (linearEntry neg a r) F G)
      ((k:ℂ)⁻¹ * c * law.mean G + ratio k α * ∑ j, pairing law F (U j) (H j))
      (b * Real.exp (-(k:ℝ))) := by
  rw [← paired_derivative law neg (a,r) hF hG hf hu hh hd]
  have hs : ContDiff ℝ 1 (fun y => F y * G y) := hF.mul hG
  cases neg
  · exact law.ibp a r hs hb
  · exact law.ibp_bar a r hs hb


end Prior

end QuantumSwitch.Accuracy.Optimal.Moderate
