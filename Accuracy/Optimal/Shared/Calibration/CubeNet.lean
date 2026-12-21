import Accuracy.Optimal.Shared.Calibration.Cube

/-! # Four fixed spherical nets suffice for product tests -/

open Matrix QIT
open scoped Matrix.Norms.L2Operator InnerProductSpace
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Calibration
open Gaussian Lower.Frame

variable {k : ℕ} {s : Finset (VecK k)} {t : ℝ}

theorem test_flip {T : Type} [Fintype T] [DecidableEq T]
    (A : CMatrix T) (x y : Vec T) : ‖test y x Aᴴ‖ = ‖test x y A‖ := by
  change ‖star y.ofLp ⬝ᵥ (Aᴴ *ᵥ x.ofLp)‖ = ‖star x.ofLp ⬝ᵥ (A *ᵥ y.ofLp)‖
  rw [star_dotProduct,norm_star,star_mulVec,conjTranspose_conjTranspose,← dotProduct_mulVec]

theorem pair_left (z : Vec (Pair k)) (y : VecK k) :
    ∃ v : VecK k, ∀ x : VecK k, ⟪pair x y,z⟫_ℂ = ⟪x,v⟫_ℂ := by
  refine ⟨WithLp.toLp 2 (fun i => ∑ j, z (i,j) * star (y j)),fun x => ?_⟩
  simp only [EuclideanSpace.inner_eq_star_dotProduct,pair,Pi.star_apply,
    dotProduct,Fintype.sum_prod_type,pairVector,star_mul,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem pair_right (z : Vec (Pair k)) (x : VecK k) :
    ∃ v : VecK k, ∀ y : VecK k, ⟪pair x y,z⟫_ℂ = ⟪y,v⟫_ℂ := by
  refine ⟨WithLp.toLp 2 (fun j => ∑ i, z (i,j) * star (x i)),fun y => ?_⟩
  simp only [EuclideanSpace.inner_eq_star_dotProduct,pair,Pi.star_apply,
    dotProduct,Fintype.sum_prod_type,pairVector,star_mul,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem dual_ball (hs : SphereNet 4 s) (ht : 0 ≤ t) (z : VecK k)
    (h : ∀ x ∈ s, ‖⟪x,z⟫_ℂ‖ ≤ t) {x : VecK k} (hx : ‖x‖ ≤ 1) :
    ‖⟪x,z⟫_ℂ‖ ≤ 4/3*t :=
  (norm_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hx).trans
    (hs.dual z ht h))

theorem pair_dual (hs : SphereNet 4 s) (ht : 0 ≤ t)
    (M : CMatrix (Pair k)) (v : Vec (Pair k))
    (h : ∀ x ∈ s, ∀ y ∈ s, ‖test (pair x y) v M‖ ≤ t)
    {x y : VecK k} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖test (pair x y) v M‖ ≤ 2*t := by
  simp only [test_inner] at h ⊢
  obtain ⟨w,hw⟩ := pair_left (action M v) y
  rw [hw]
  refine le_trans (dual_ball hs (show 0 ≤ 4/3*t by positivity) w ?_ hx) (by linarith)
  intro u hu
  rw [← hw]
  obtain ⟨r,hr⟩ := pair_right (action M v) u
  rw [hr]
  exact dual_ball hs ht r (fun l hl => by rw [← hr]; exact h u hu l hl) hy

abbrev Four (k : ℕ) := VecK k × VecK k × VecK k × VecK k

def four (s : Finset (VecK k)) : Finset (Four k) := s ×ˢ s ×ˢ s ×ˢ s

def coeff (x : Four k) := test (pair x.1 x.2.1) (pair x.2.2.1 x.2.2.2)

theorem four_bound (hs : SphereNet 4 s) {x : Four k} (h : x ∈ four s)
    (M : CMatrix (Pair k)) : ‖coeff x M‖ ≤ ‖M‖ := by
  simp only [four,Finset.mem_product] at h
  exact test_bound (pair_le (hs.unit _ h.1).le (hs.unit _ h.2.1).le)
    (pair_le (hs.unit _ h.2.2.1).le (hs.unit _ h.2.2.2).le) M

set_option maxHeartbeats 700000 in
theorem four_test (hs : SphereNet 4 s) (ht : 0 ≤ t) {M : CMatrix (Pair k)}
    (h : ∀ x ∈ four s, ‖coeff x M‖ ≤ t) : CubeBound M (4*t) := by
  intro x y u v hx hy hu hv
  rw [← test_flip,show 4*t = 2*(2*t) by ring]
  refine pair_dual hs (t:=2*t) (by positivity) Mᴴ (pair x y) ?_ hu hv
  intro a ha b hb
  rw [test_flip]
  refine pair_dual hs ht M (pair a b) ?_ hx hy
  intro i hi j hj
  exact h (i,j,a,b) (by simp [four,hi,hj,ha,hb])

end QuantumSwitch.Accuracy.Optimal.Shared.Calibration
